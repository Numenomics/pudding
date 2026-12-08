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
    argumentCount := 2,
    isUnsafe := false,
    locals := (_root_.List.append [
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 4),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 4),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 4),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 4),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2),
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2)
      ]
      [
        Trusted.MirAst.MirTy.never,
        Trusted.MirAst.MirTy.unit,
        Trusted.MirAst.MirTy.never
      ]),
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.storageLive 4)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 1),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 6),
          (Trusted.MirAst.StatementKind.storageLive 7),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 7 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 10))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 8)
            ]
            2)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 7),
          (Trusted.MirAst.StatementKind.storageLive 8),
          (Trusted.MirAst.StatementKind.storageLive 9),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageLive 10),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 10 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.call
          1
          [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 9 [])),
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 10 []))
          ]
          (Trusted.MirAst.Place.mk 8 [])
          (some 3)
          Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 10),
          (Trusted.MirAst.StatementKind.storageDead 9),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 1 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 8 [])))),
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.storageLive 11),
          (Trusted.MirAst.StatementKind.storageLive 12),
          (Trusted.MirAst.StatementKind.storageLive 13),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 13 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 12 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 13 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 9))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.switchInt
          (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 12 []))
          (Trusted.MirAst.SwitchTargets.mk
            [
              ((BitVec.ofNat 128 0), 6)
            ]
            4)),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 13),
          (Trusted.MirAst.StatementKind.storageLive 14),
          (Trusted.MirAst.StatementKind.storageLive 15),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 15 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 []))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.call
          2
          [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 15 []))
          ]
          (Trusted.MirAst.Place.mk 14 [])
          (some 5)
          Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 15),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 2 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 14 [])))),
          (Trusted.MirAst.StatementKind.storageDead 14),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 11 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 7),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 13),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 11 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 7),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 12),
          (Trusted.MirAst.StatementKind.storageDead 11),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.add (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
          (Trusted.MirAst.StatementKind.storageDead 6)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.goto 1),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 7),
          (Trusted.MirAst.StatementKind.storageLive 17),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk Trusted.MirAst.MirTy.unit Trusted.MirAst.ConstLit.zeroSized)))),
          (Trusted.MirAst.StatementKind.storageDead 17),
          (Trusted.MirAst.StatementKind.storageDead 6),
          (Trusted.MirAst.StatementKind.storageDead 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [])))),
          (Trusted.MirAst.StatementKind.storageDead 3)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 80), (_root_.Char.ofNat 104)])
      (_root_.String.ofList [(_root_.Char.ofNat 105), (_root_.Char.ofNat 108), (_root_.Char.ofNat 111), (_root_.Char.ofNat 120), (_root_.Char.ofNat 52), (_root_.Char.ofNat 120), (_root_.Char.ofNat 51), (_root_.Char.ofNat 50), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 98), (_root_.Char.ofNat 108), (_root_.Char.ofNat 111), (_root_.Char.ofNat 99), (_root_.Char.ofNat 107)])),
    isExternal := false
  }

def body_1 : Trusted.MirAst.Body :=
  {
    argumentCount := 2,
    isUnsafe := false,
    locals := (_root_.List.append [
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 4),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 4),
        (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
        Trusted.MirAst.MirTy.bool,
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
        (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false)
      ]
      (_root_.List.append [
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false)
        ]
        [
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
          Trusted.MirAst.MirTy.bool,
          (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false)
        ])),
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 3528531795)))) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false))),
          (Trusted.MirAst.StatementKind.storageLive 5),
          (Trusted.MirAst.StatementKind.storageLive 6),
          (Trusted.MirAst.StatementKind.storageLive 7),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 7 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 4))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 8 [])) true Trusted.MirAst.AssertKind.boundsCheck 1 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 6 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [(Trusted.MirAst.ProjectionElem.index 7)])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 [])) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false))),
          (Trusted.MirAst.StatementKind.storageDead 6)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.sysrootCall
          (Trusted.MirAst.SysrootNumOp.mk Trusted.MirAst.SysrootNumKind.wrappingMul Trusted.MirAst.IntWidth.i64 false)
          [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 4 [])),
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 5 []))
          ]
          (Trusted.MirAst.Place.mk 3 [])
          (some 2)
          Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := (_root_.List.append [
            (Trusted.MirAst.StatementKind.storageDead 5),
            (Trusted.MirAst.StatementKind.storageDead 4),
            (Trusted.MirAst.StatementKind.storageDead 7),
            (Trusted.MirAst.StatementKind.storageLive 9),
            (Trusted.MirAst.StatementKind.storageLive 10),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 10 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 10 [])) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false))),
            (Trusted.MirAst.StatementKind.storageDead 10),
            (Trusted.MirAst.StatementKind.storageLive 11),
            (Trusted.MirAst.StatementKind.storageLive 12),
            (Trusted.MirAst.StatementKind.storageLive 13),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 13 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 3 [])))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 12 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.shr (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 13 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 32)))))),
            (Trusted.MirAst.StatementKind.storageDead 13),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 11 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 12 [])) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false))),
            (Trusted.MirAst.StatementKind.storageDead 12)
          ]
          [
            (Trusted.MirAst.StatementKind.storageLive 14),
            (Trusted.MirAst.StatementKind.storageLive 15),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 15 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 3449720151)))) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false))),
            (Trusted.MirAst.StatementKind.storageLive 16),
            (Trusted.MirAst.StatementKind.storageLive 17),
            (Trusted.MirAst.StatementKind.storageLive 18),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 18 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 2)))))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 19 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 18 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 4))))))
          ]),
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 19 [])) true Trusted.MirAst.AssertKind.boundsCheck 3 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 17 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [(Trusted.MirAst.ProjectionElem.index 18)])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 16 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 17 [])) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false))),
          (Trusted.MirAst.StatementKind.storageDead 17)
        ],
        terminator := (Trusted.MirAst.TerminatorKind.sysrootCall
          (Trusted.MirAst.SysrootNumOp.mk Trusted.MirAst.SysrootNumKind.wrappingMul Trusted.MirAst.IntWidth.i64 false)
          [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 15 [])),
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 16 []))
          ]
          (Trusted.MirAst.Place.mk 14 [])
          (some 4)
          Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := (_root_.List.append [
            (Trusted.MirAst.StatementKind.storageDead 16),
            (Trusted.MirAst.StatementKind.storageDead 15),
            (Trusted.MirAst.StatementKind.storageDead 18),
            (Trusted.MirAst.StatementKind.storageLive 20),
            (Trusted.MirAst.StatementKind.storageLive 21),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 21 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 14 [])))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 20 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 21 [])) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false))),
            (Trusted.MirAst.StatementKind.storageDead 21),
            (Trusted.MirAst.StatementKind.storageLive 22),
            (Trusted.MirAst.StatementKind.storageLive 23),
            (Trusted.MirAst.StatementKind.storageLive 24),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 24 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 14 [])))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 23 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.shr (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 24 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 true) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 32)))))),
            (Trusted.MirAst.StatementKind.storageDead 24),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 22 []) (Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.intToInt (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 23 [])) (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false))),
            (Trusted.MirAst.StatementKind.storageDead 23)
          ]
          [
            (Trusted.MirAst.StatementKind.storageLive 25),
            (Trusted.MirAst.StatementKind.storageLive 26),
            (Trusted.MirAst.StatementKind.storageLive 27),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 27 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 22 [])))),
            (Trusted.MirAst.StatementKind.storageLive 28),
            (Trusted.MirAst.StatementKind.storageLive 29),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 29 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1)))))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 30 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 29 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 4))))))
          ]),
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 30 [])) true Trusted.MirAst.AssertKind.boundsCheck 5 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 28 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [(Trusted.MirAst.ProjectionElem.index 29)])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 26 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.bitXor (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 27 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 28 [])))),
          (Trusted.MirAst.StatementKind.storageDead 28),
          (Trusted.MirAst.StatementKind.storageDead 27),
          (Trusted.MirAst.StatementKind.storageLive 31),
          (Trusted.MirAst.StatementKind.storageLive 32),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 32 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 33 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 32 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 2))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 33 [])) true Trusted.MirAst.AssertKind.boundsCheck 6 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 31 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [(Trusted.MirAst.ProjectionElem.index 32)])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 25 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.bitXor (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 26 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 31 [])))),
          (Trusted.MirAst.StatementKind.storageDead 31),
          (Trusted.MirAst.StatementKind.storageDead 26),
          (Trusted.MirAst.StatementKind.storageLive 34),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 34 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 20 [])))),
          (Trusted.MirAst.StatementKind.storageLive 35),
          (Trusted.MirAst.StatementKind.storageLive 36),
          (Trusted.MirAst.StatementKind.storageLive 37),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 37 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 11 [])))),
          (Trusted.MirAst.StatementKind.storageLive 38),
          (Trusted.MirAst.StatementKind.storageLive 39),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 39 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 3)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 40 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 39 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 4))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 40 [])) true Trusted.MirAst.AssertKind.boundsCheck 7 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 38 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [(Trusted.MirAst.ProjectionElem.index 39)])))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 36 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.bitXor (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 37 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 38 [])))),
          (Trusted.MirAst.StatementKind.storageDead 38),
          (Trusted.MirAst.StatementKind.storageDead 37),
          (Trusted.MirAst.StatementKind.storageLive 41),
          (Trusted.MirAst.StatementKind.storageLive 42),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 42 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 43 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 42 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 2))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 43 [])) true Trusted.MirAst.AssertKind.boundsCheck 8 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := (_root_.List.append [
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 41 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 2 [(Trusted.MirAst.ProjectionElem.index 42)])))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 35 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.bitXor (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 36 [])) (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 41 [])))),
            (Trusted.MirAst.StatementKind.storageDead 41),
            (Trusted.MirAst.StatementKind.storageDead 36),
            (Trusted.MirAst.StatementKind.storageLive 44),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 44 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 9 [])))),
            (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.aggregateArray (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) [
              (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 25 [])),
              (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 34 [])),
              (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 35 [])),
              (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 44 []))
            ])),
            (Trusted.MirAst.StatementKind.storageDead 44),
            (Trusted.MirAst.StatementKind.storageDead 35),
            (Trusted.MirAst.StatementKind.storageDead 34),
            (Trusted.MirAst.StatementKind.storageDead 25),
            (Trusted.MirAst.StatementKind.storageDead 22),
            (Trusted.MirAst.StatementKind.storageDead 20),
            (Trusted.MirAst.StatementKind.storageDead 14),
            (Trusted.MirAst.StatementKind.storageDead 11),
            (Trusted.MirAst.StatementKind.storageDead 9)
          ]
          [
            (Trusted.MirAst.StatementKind.storageDead 3),
            (Trusted.MirAst.StatementKind.storageDead 42),
            (Trusted.MirAst.StatementKind.storageDead 39),
            (Trusted.MirAst.StatementKind.storageDead 32),
            (Trusted.MirAst.StatementKind.storageDead 29)
          ]),
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 80), (_root_.Char.ofNat 104)])
      (_root_.String.ofList [(_root_.Char.ofNat 105), (_root_.Char.ofNat 108), (_root_.Char.ofNat 111), (_root_.Char.ofNat 120), (_root_.Char.ofNat 52), (_root_.Char.ofNat 120), (_root_.Char.ofNat 51), (_root_.Char.ofNat 50), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 114), (_root_.Char.ofNat 111), (_root_.Char.ofNat 117), (_root_.Char.ofNat 110), (_root_.Char.ofNat 100)])),
    isExternal := false
  }

def body_2 : Trusted.MirAst.Body :=
  {
    argumentCount := 1,
    isUnsafe := false,
    locals := [
      (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2),
      (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) 2),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      Trusted.MirAst.MirTy.bool,
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false),
      (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false),
      Trusted.MirAst.MirTy.bool
    ],
    basicBlocks := [
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageLive 2),
          (Trusted.MirAst.StatementKind.storageLive 3),
          (Trusted.MirAst.StatementKind.storageLive 4),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 4 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 0)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 5 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 4 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 2))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 5 [])) true Trusted.MirAst.AssertKind.boundsCheck 1 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 3 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [(Trusted.MirAst.ProjectionElem.index 4)]))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.sysrootCall
          (Trusted.MirAst.SysrootNumOp.mk Trusted.MirAst.SysrootNumKind.wrappingAdd Trusted.MirAst.IntWidth.i32 false)
          [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 3 [])),
            (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 2654435769))))
          ]
          (Trusted.MirAst.Place.mk 2 [])
          (some 2)
          Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 3),
          (Trusted.MirAst.StatementKind.storageLive 6),
          (Trusted.MirAst.StatementKind.storageLive 7),
          (Trusted.MirAst.StatementKind.storageLive 8),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 8 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 1)))))),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 9 []) (Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.lt (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 8 [])) (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 2))))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.assert (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 9 [])) true Trusted.MirAst.AssertKind.boundsCheck 3 Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 7 []) (Trusted.MirAst.Rvalue.use (Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk 1 [(Trusted.MirAst.ProjectionElem.index 8)]))))
        ],
        terminator := (Trusted.MirAst.TerminatorKind.sysrootCall
          (Trusted.MirAst.SysrootNumOp.mk Trusted.MirAst.SysrootNumKind.wrappingAdd Trusted.MirAst.IntWidth.i32 false)
          [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 7 [])),
            (Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 3144134277))))
          ]
          (Trusted.MirAst.Place.mk 6 [])
          (some 4)
          Trusted.MirAst.UnwindAction.continue_),
        cleanup := false
      } : Trusted.MirAst.BasicBlock),
      ({
        statements := [
          (Trusted.MirAst.StatementKind.storageDead 7),
          (Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk 0 []) (Trusted.MirAst.Rvalue.aggregateArray (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i32 false) [
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 2 [])),
            (Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 6 []))
          ])),
          (Trusted.MirAst.StatementKind.storageDead 6),
          (Trusted.MirAst.StatementKind.storageDead 2),
          (Trusted.MirAst.StatementKind.storageDead 8),
          (Trusted.MirAst.StatementKind.storageDead 4)
        ],
        terminator := Trusted.MirAst.TerminatorKind.return_,
        cleanup := false
      } : Trusted.MirAst.BasicBlock)
    ],
    identity := (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 114), (_root_.Char.ofNat 117), (_root_.Char.ofNat 115), (_root_.Char.ofNat 116), (_root_.Char.ofNat 45), (_root_.Char.ofNat 112), (_root_.Char.ofNat 97), (_root_.Char.ofNat 116), (_root_.Char.ofNat 104), (_root_.Char.ofNat 45), (_root_.Char.ofNat 118), (_root_.Char.ofNat 49), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 80), (_root_.Char.ofNat 104)])
      (Trusted.MirAst.stringAppend (_root_.String.ofList [(_root_.Char.ofNat 105), (_root_.Char.ofNat 108), (_root_.Char.ofNat 111), (_root_.Char.ofNat 120), (_root_.Char.ofNat 52), (_root_.Char.ofNat 120), (_root_.Char.ofNat 51), (_root_.Char.ofNat 50), (_root_.Char.ofNat 58), (_root_.Char.ofNat 58), (_root_.Char.ofNat 98), (_root_.Char.ofNat 117), (_root_.Char.ofNat 109), (_root_.Char.ofNat 112), (_root_.Char.ofNat 95), (_root_.Char.ofNat 107)])
        (_root_.String.ofList [(_root_.Char.ofNat 101), (_root_.Char.ofNat 121)]))),
    isExternal := false
  }

def program : Trusted.MirAst.Program :=
  {
    pointerWidthBits := 64,
    mirProfileVersion := 2,
    scope := Trusted.MirAst.VerificationScope.unit,
    entryDefId := 0,
    bodies := [
      body_0,
      body_1,
      body_2
    ],
    overflowChecks := false,
    panicStrategy := Trusted.MirAst.PanicStrategy.unwind,
    hasLocalPanicHandler := false
  }

end Captured

end
