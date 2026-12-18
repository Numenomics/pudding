"""Arithmetic decoding from a finite bit prefix. All missing digits are zero."""

WIDTH=128
LIMIT=2821772556
MOD=1<<WIDTH


class Tape:
    def __init__(self,bits,cap=LIMIT):
        if type(cap) is not int or cap<0:
            raise ValueError("nonnegative bit budget required")
        self.used=0
        self.cap=cap
        self.bits=bits
        self.r=1
        self.a=0

    def current(self):
        if self.r<MOD:
            size=WIDTH+1-self.r.bit_length()
            take=min(self.cap-self.used,size)
            fresh=self.bits(take) if take else 0
            if type(fresh) is not int or not 0<=fresh<1<<take:
                raise ValueError("supply an unsigned word of the requested length")
            self.a=(self.a<<size)+(fresh<<(size-take))
            self.used+=take
            self.r<<=size
        return self.a,self.r

    def keep(self,lo,hi):
        if not (0<=lo<=self.a<hi<=self.r):
            raise ArithmeticError("inconsistent range")
        self.a-=lo
        self.r=hi-lo

    def choice(self,weights):
        """Exact range rounding for any finite list of nonnegative integers."""
        a,r=self.current()
        total=sum(weights)
        if total<=0 or any(v<0 for v in weights):
            raise ValueError("invalid masses")
        v=lo=0
        for i,w in enumerate(weights):
            v+=w
            hi=r*v//total
            if a<hi:
                self.keep(lo,hi)
                return i
            lo=hi
        raise ArithmeticError("end of range")
