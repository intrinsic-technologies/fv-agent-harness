import Kernel.Proofs.GprFamilyRegs

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Gpr

inductive Prefix where
  | bare
  | rex32 (rex : UInt8)
  | rex64 (rex : UInt8)
  deriving DecidableEq

inductive Op where
  | add | bor | band | sub | bxor | cmp | mov | test | testByte
  | cmov (cc : BitVec 4)
  deriving DecidableEq

structure Code where
  op : Op
  pre : Prefix
  modrm : UInt8
  deriving DecidableEq

def Prefix.valid : Prefix → Prop
  | .bare => True
  | .rex32 p => RexNoWPrefix p.toBitVec
  | .rex64 p => RexWPrefix p.toBitVec

instance (p : Prefix) : Decidable p.valid := by
  cases p <;> simp only [Prefix.valid,RexNoWPrefix,RexWPrefix] <;> infer_instance

def Prefix.pick (p : Prefix) (short : UInt8 → Form) (narrow wide : UInt8 → UInt8 → Form) :
    UInt8 → Form :=
  match p with
  | .bare => short
  | .rex32 rex => narrow rex
  | .rex64 rex => wide rex

def Op.form (op : Op) (p : Prefix) : UInt8 → Form :=
  match op with
  | .add => p.pick add32 add32X add64
  | .bor => p.pick or32 or32X or64
  | .band => p.pick and32 and32X and64
  | .sub => p.pick sub32 sub32X sub64
  | .bxor => p.pick xor32 xor32X xor64
  | .cmp => p.pick cmpReg32 cmpReg32X cmp64
  | .mov => p.pick move32 move32X move
  | .test => p.pick test32 test32X test64
  | .testByte => p.pick test8 test8X test8X
  | .cmov cc => p.pick (cmov32 cc) (fun r => cmov32X r cc) (fun r => cmov64 r cc)

def Code.form (c : Code) : Form := c.op.form c.pre c.modrm

omit [Kernel.Proofs.NetworkConfig] in
private theorem verifiedPick {p : Prefix} {m : UInt8} (hp : p.valid) (hm : modrmMod m = 3)
    {short : UInt8 → Form} {narrow wide : UInt8 → UInt8 → Form}
    (plain : ∀ m, modrmMod m = 3 → Verified (short m))
    (reg : ∀ (r m : UInt8), RexNoWPrefix r.toBitVec → modrmMod m = 3 → Verified (narrow r m))
    (full : ∀ (r m : UInt8), RexWPrefix r.toBitVec → modrmMod m = 3 → Verified (wide r m)) :
    Verified (p.pick short narrow wide m) := by
  cases p with
  | bare => exact plain m hm
  | rex32 r => exact reg r m hp hm
  | rex64 r => exact full r m hp hm

omit [Kernel.Proofs.NetworkConfig] in
theorem Op.verified (op : Op) {p : Prefix} {m : UInt8}
    (hp : p.valid) (hm : modrmMod m = 3) : Verified (op.form p m) := by
  cases op with
  | add => exact verifiedPick hp hm add32_ok add32X_ok add64_ok
  | bor => exact verifiedPick hp hm or32_ok or32X_ok or64_ok
  | band => exact verifiedPick hp hm and32_ok and32X_ok and64_ok
  | sub => exact verifiedPick hp hm sub32_ok sub32X_ok sub64_ok
  | bxor => exact verifiedPick hp hm xor32_ok xor32X_ok xor64_ok
  | cmp => exact verifiedPick hp hm cmpReg32_ok cmpReg32X_ok cmp64_ok
  | mov => exact verifiedPick hp hm move32_ok move32X_ok move_ok
  | test => exact verifiedPick hp hm test32_ok test32X_ok test64_ok
  | testByte =>
    exact verifiedPick (narrow := test8X) (wide := test8X) hp hm test8_ok
      (fun r m h => test8X_ok r m h.rexPrefix) (fun r m h => test8X_ok r m h.rexPrefix)
  | cmov cc =>
    exact verifiedPick (narrow := fun r => cmov32X r cc)
      (wide := fun r => cmov64 r cc) hp hm (cmov32_ok cc)
      (fun r => cmov32X_ok r cc) (fun r => cmov64_ok r cc)

omit [Kernel.Proofs.NetworkConfig] in
theorem Op.stable (op : Op) (p : Prefix) (m : UInt8) : Local (op.form p m) := by
  apply local_of_mem
  intro x ram _ g
  cases op <;> cases p <;> exact ⟨g,fun _ => rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Op.trace (op : Op) (p : Prefix) (m : UInt8) : BootPair.TraceStable (op.form p m) := by
  intro z t
  cases op <;> cases p <;> rfl

private def detect (r : UInt8) : Prefix := if r < 0x48 then .rex32 r else .rex64 r

private def opcode : UInt8 → Option Op
  | 0x01 => some .add
  | 0x09 => some .bor
  | 0x21 => some .band
  | 0x29 => some .sub
  | 0x31 => some .bxor
  | 0x39 => some .cmp
  | 0x89 => some .mov
  | 0x85 => some .test
  | 0x84 => some .testByte
  | _ => none

private def parse : List UInt8 → Option Code
  | [op,m] => (opcode op).map (fun k => ⟨k,.bare,m⟩)
  | [0x0f,op,m] => some ⟨.cmov (op.toBitVec.setWidth 4),.bare,m⟩
  | [r,op,m] => (opcode op).map (fun k => ⟨k,detect r,m⟩)
  | [r,0x0f,op,m] => some ⟨.cmov (op.toBitVec.setWidth 4),detect r,m⟩
  | _ => none

def decode (bytes : List UInt8) : Option Code := do
  let c ← parse bytes
  if c.pre.valid ∧ modrmMod c.modrm = 3 ∧ c.form.bytes = bytes then some c else none

omit [Kernel.Proofs.NetworkConfig] in
theorem decodeSound {bytes : List UInt8} {c : Code} (h : decode bytes = some c) :
    Verified c.form ∧ Local c.form ∧ BootPair.TraceStable c.form ∧ c.form.bytes = bytes := by
  unfold decode at h
  cases read : parse bytes with
  | none => rw [read] at h; contradiction
  | some d =>
    rw [read] at h
    change (if d.pre.valid ∧ modrmMod d.modrm = 3 ∧ d.form.bytes = bytes
      then some d else none) = some c at h
    split at h
    · rename_i valid
      obtain rfl := Option.some.inj h
      exact ⟨d.op.verified valid.1 valid.2.1,d.op.stable _ _,d.op.trace _ _,valid.2.2⟩
    · contradiction

def decodeAt (pc : Addr) (len : Nat) : Option Code :=
  let bs := (List.range len).map (fun i => pinnedByte (pc.toNat - 0x1ff000 + i))
  if Encoded pc bs then decode bs else none

omit [Kernel.Proofs.NetworkConfig] in
theorem site {pc : Addr} {len : Nat} {c : Code} (h : decodeAt pc len = some c) :
    Site pc c.form := by
  unfold decodeAt at h
  dsimp only at h
  split at h
  · rename_i encoded
    obtain ⟨ok,locality,trace,bytes⟩ := decodeSound h
    exact ⟨ok,locality,bytes.symm ▸ encoded,trace⟩
  · contradiction

end Gpr
end Kernel.Proofs.Direct.Form
