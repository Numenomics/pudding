// The harness emits one fixed-width hexadecimal line per result word.
//
// Output channel: the lean-miri native runner initializes fd 1 as a null sink
// (`muteOutput := true` in tools/NativeRunner.lean), so a libc `write(1, ...)`
// is accepted but discarded there. Miri's `miri_write_to_stdout` host effect
// is routed to the runner's real stdout. The interpreted builds
// (`--cfg miri_entry`, used for both lean-miri and the reference Miri) use that
// shim; the native build uses libc `write`. Both receive the same bytes.
#[cfg(miri_entry)]
unsafe extern "Rust" {
    fn miri_write_to_stdout(bytes: &[u8]);
}

#[cfg(not(miri_entry))]
unsafe extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
}

pub struct Report {
    bytes: [u8; 17 * 64],
    len: usize,
}

impl Report {
    pub fn new() -> Self {
        Self { bytes: [0; 17 * 64], len: 0 }
    }

    pub fn word(&mut self, mut value: u64) {
        let start = self.len;
        for i in (0..16).rev() {
            let digit = (value & 15) as u8;
            self.bytes[start + i] = if digit < 10 { b'0' + digit } else { b'a' + (digit - 10) };
            value >>= 4;
        }
        self.bytes[start + 16] = b'\n';
        self.len += 17;
    }

    #[cfg(miri_entry)]
    pub fn flush(self) {
        // SAFETY: Miri's host-output shim reads the initialized prefix of the live array.
        unsafe { miri_write_to_stdout(&self.bytes[..self.len]) };
    }

    #[cfg(not(miri_entry))]
    pub fn flush(self) {
        // SAFETY: the live stack array contains `len` initialized output bytes.
        let count = unsafe { write(1, self.bytes.as_ptr(), self.len) };
        assert!(count == self.len as isize);
    }
}
