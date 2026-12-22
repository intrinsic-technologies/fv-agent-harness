import Kernel.Proofs.PrepPciCompare
import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.PrepQuietNearForm

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Machine X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

inductive Check where
  | word (v : BitVec 32)
  | masked (mask v : BitVec 32)
  | clear (mask : BitVec 32)
  | command
  | bridge
  | uart

namespace Check

def accept : Check → BitVec 32 → Prop
  | .word v, x => x = v
  | .masked m v, x => x &&& m = v
  | .clear m, x => x &&& m = 0
  | .command, x => x.extractLsb' 0 16 = 0
  | .bridge, x => (~~~x).extractLsb' 0 8 &&& 6 = 0
  | .uart, x => x.extractLsb' 0 8 &&& 2 ≠ 0

def first : Check → Form
  | .word v => cmpEax v
  | .masked m _ => andEax m
  | .clear m => testEax m
  | .command => testAx
  | .bridge => notEax
  | .uart => testAl 2

def second : Check → Option Form
  | .masked _ v => some (cmpEax v)
  | .bridge => some (testAl 6)
  | _ => none

def cc : Check → BitVec 4
  | .uart => 4
  | _ => 5

def run (c : Check) (x : View) (q r : Sample) : View :=
  let y := (c.first.eval x q).apply x
  match c.second with
  | none => y
  | some op => (op.eval y r).apply y

omit [Kernel.Proofs.NetworkConfig] in
private theorem test_ne {n} (b : Bool) (x y : BitVec n) :
    condHolds 5 (testSpec b x y) = !(x &&& y == 0) := rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem test_eq {n} (b : Bool) (x y : BitVec n) :
    condHolds 4 (testSpec b x y) = (x &&& y == 0) := rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem masked_value {n} (b : Bool) (x y : BitVec n) :
    (andSpec b x y).1 = x &&& y := rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem pass (c : Check) {x : View} {value : BitVec 32} (eax : x.regs[0] = value.setWidth 64)
    (q r : Sample) :
    condHolds c.cc (StatusFlags.ofRFLAGS (c.run x q r).flags) = false ↔ c.accept value := by
  cases c <;>
    simp only [cc,run,first,second,accept,cmpEax,andEax,testEax,testAx,notEax,testAl,
      Form.flagOp,Form.alu,Form.assign,Effect.apply,View.put,StatusFlags.ofRFLAGS_store,
      Vector.getElem_set,gprIndex,BitVec.reduceToNat,ite_true,
      eax,low_eax,low_ax,low_al,masked_value,notSpec,BitVec.signExtend_eq,neq_branch,
      test_ne,test_eq,BitVec.and_self,Bool.not_eq_false',beq_iff_eq,beq_eq_false_iff_ne]

def next (pc : Addr) (op : Form) : Addr := pc + BitVec.ofNat 64 op.bytes.length

def jcc (c : Check) (pc : Addr) : Addr :=
  match c.second with
  | none => next pc c.first
  | some op => next (next pc c.first) op

def disp (c : Check) (pc : Addr) : BitVec 32 :=
  (0x20b6cd#64 - (c.jcc pc + 6)).setWidth 32

def Here (pc : Addr) (op : Form) : Prop :=
  Encoded pc op.bytes ∧ pc ≠ 0x208000 ∧ pc ≠ 0x2074a0

def Tail (pc : Addr) : Option Form → Prop
  | none => True
  | some op => Here pc op

instance (pc : Addr) (op : Form) : Decidable (Here pc op) := by
  unfold Here
  infer_instance

instance (pc : Addr) (op : Option Form) : Decidable (Tail pc op) := by
  cases op <;> unfold Tail <;> infer_instance

def Code (c : Check) (pc fall : Addr) : Prop :=
  Here pc c.first ∧ Tail (next pc c.first) c.second ∧
  Here (c.jcc pc) (PrepCert.Form.jccNear c.cc (c.disp pc)) ∧
  c.jcc pc + 6 + (c.disp pc).signExtend 64 = 0x20b6cd ∧
  c.jcc pc + 6 = fall ∧ inText fall

instance (c : Check) (pc fall : Addr) : Decidable (c.Code pc fall) := by
  unfold Code inText
  infer_instance

end Check

omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b126 : Check.Code (.word 0xec201d0f) 0x20b126 0x20b131 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b14a : Check.Code (.word 0xbec21d0f) 0x20b14a 0x20b155 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b16e : Check.Code (.word 0x82501d0f) 0x20b16e 0x20b179 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b192 : Check.Code (.masked 0xffffff00 0x02000000) 0x20b192 0x20b1a2 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b1bb : Check.Code (.clear 0xff0000) 0x20b1bb 0x20b1c6 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b1df : Check.Code (.command) 0x20b1df 0x20b1e8 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b201 : Check.Code (.masked 0xffff0000 0x06040000) 0x20b201 0x20b211 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b22a : Check.Code (.masked 0x7f0000 0x010000) 0x20b22a 0x20b23a := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b253 : Check.Code (.bridge) 0x20b253 0x20b25d := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b276 : Check.Code (.masked 0xffffff 0x30302e) 0x20b276 0x20b286 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b29f : Check.Code (.word 0xa810a800) 0x20b29f 0x20b2aa := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b2c3 : Check.Code (.word 0xfdf1fd01) 0x20b2c3 0x20b2ce := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b2e7 : Check.Code (.word 0x22ff) 0x20b2e7 0x20b2f2 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b30b : Check.Code (.word 0x22ff) 0x20b30b 0x20b316 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b32f : Check.Code (.masked 0xffff0000 0x07000000) 0x20b32f 0x20b33f := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b358 : Check.Code (.clear 0x7f0000) 0x20b358 0x20b363 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b37c : Check.Code (.uart) 0x20b37c 0x20b384 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem check_20b39d : Check.Code (.word 0xea600000) 0x20b39d 0x20b3a8 := by decide +kernel

end Kernel.Proofs.Direct.PrepPci
