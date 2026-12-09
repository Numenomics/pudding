-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirAst

@[expose] public section

namespace Captured

def body_0 : Trusted.MirAst.Body :=
  {
    argumentCount := 3,
    isUnsafe := false,
    locals := [
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false)
    ],
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.storageLive 5),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageLive 6),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.mul (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 5 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 [])))),
          (Trusted.MirAst.StatementKind.storageDead 6),
          (Trusted.MirAst.StatementKind.storageDead 5),
          (Trusted.MirAst.StatementKind.storageLive 7),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.add (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 4 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 7 [])))),
          (Trusted.MirAst.StatementKind.storageDead 7),
          (Trusted.MirAst.StatementKind.storageDead 4)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 102), (_root_.Char.ofNat 108)])
      (_root_.String.ofList [(_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 95), (_root_.Char.ofNat 105), (_root_.Char.ofNat 110), (_root_.Char.ofNat 100), (_root_.Char.ofNat 101), (_root_.Char.ofNat 120)])),
    isExternal := false
  }

def program : Trusted.MirAst.Program :=
  {
    pointerWidthBits := 64,
    mirProfileVersion := 1,
    scope := Trusted.MirAst.VerificationScope.unit,
    entryDefId := 0,
    bodies := [body_0],
    overflowChecks := false,
    panicStrategy := Trusted.MirAst.PanicStrategy.unwind,
    hasLocalPanicHandler := false
  }

end Captured

end
