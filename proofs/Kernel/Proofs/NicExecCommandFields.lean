import Kernel.Proofs.NicExecCommandFailure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

def attrByte (p : Addr) : Prop :=
  Window 0x123fe60 48 p ∨ Window 0x123feb8 6 p ∨ Window 0x62a9c6 6 p

omit [Kernel.Proofs.NetworkConfig] in
theorem attrByte.protected (hw : valid w) (hp : attrByte p) : NicAdmin.Protected w p := by
  apply protectedOfWorkspace hw
  unfold attrByte Window at hp
  unfold Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem attrByte.span (hw : valid w) (fr : Frame (Features.Kept w) m n) :
    Frame attrByte m n := by
  apply fr.mono
  intro a ha
  refine ⟨(attrByte.protected hw ha).1,?_⟩
  unfold attrByte Window at ha
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem attrByte.equal (fr : Frame attrByte m n) (eq : MacCompare.Equal m) :
    MacCompare.Equal n := by
  intro a ha
  have left : attrByte (0x123feb8 + bump a) := by
    right; left
    unfold Window bump
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have right : attrByte (0x62a9c6 + bump a) := by
    right; right
    unfold Window bump
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  exact (fr _ left).trans ((eq a ha).trans (fr _ right).symm)

theorem Returned.attr (q : Returned w e sig 0x123fd58 ptr dst ret h i x j y)
    (cmd : 0x123fd60 ≤ ptr.toNat ∧ ptr.toNat + 64 ≤ 0x123fe60)
    (reply : 0x123fd60 ≤ dst.toNat ∧ dst.toNat + 64 ≤ 0x123fe60) :
    Frame attrByte x.cpu.external y.cpu.external := by
  apply q.call.frame.mono
  intro a ha
  have sum : (ptr+3).toNat = ptr.toNat + 3 := addr_sum ptr 3 (by omega)
  refine ⟨attrByte.protected q.call.ready.cpu.world ha,?_,⟨?_,?_⟩,?_,?_⟩
  all_goals
    unfold attrByte Window at ha
    first
    | unfold Window; change ¬ (0x123fcf8 ≤ a.toNat ∧ a.toNat < 0x123fcf8 + 96); omega
    | unfold Window; omega
    | intro eqa; rw [eqa,sum] at ha; omega

structure FeatureReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs r : Regs) (start h : Nat)
    (ptr dst ret : Addr) (j : Nat) (y : PlatformState) : Prop where
  cut : ∃ i x, Cursor w e sig b t regs start h i x ∧
    Returned w e sig 0x123fd58 ptr dst ret h i x j y ∧
    Frame (CallerByte w) x.cpu.external y.cpu.external
  bp : y.cpu.GPR[5] = 0x123fe80
  base : y.cpu.GPR[12] = 0xb2d05e00
  zero : h = 3 → y.cpu.GPR[14] = 0
  saved : NicAdmin.Attr.Saved r y.cpu.external
  equal : MacCompare.Equal y.cpu.external

theorem Returned.feature (q : Returned w e sig 0x123fd58 ptr dst ret h i x j y)
    (cur : Cursor w e sig b t regs start h i x)
    (cmd : 0x123fd60 ≤ ptr.toNat ∧ ptr.toNat + 64 ≤ 0x123fe60)
    (reply : 0x123fd60 ≤ dst.toNat ∧ dst.toNat + 64 ≤ 0x123fe60)
    (bp : x.cpu.GPR[5] = 0x123fe80) (base : x.cpu.GPR[12] = 0xb2d05e00)
    (zero : h = 3 → x.cpu.GPR[14] = 0)
    (saved : NicAdmin.Attr.Saved r x.cpu.external) (eq : MacCompare.Equal x.cpu.external) :
    FeatureReply w e sig b t regs r start h ptr dst ret j y := by
  have fr := q.attr cmd reply
  have keep := q.frame (.inl rfl) ⟨cmd.1,by omega⟩ ⟨reply.1,by omega⟩
  exact ⟨⟨i,x,cur,q,keep⟩,(q.call.keep 5 (by decide) (by decide)).trans bp,
    (q.call.keep 12 (by decide) (by decide)).trans base,
    fun hx => (q.call.keep 14 (by decide) (by decide)).trans (zero hx),
    saved.frame (fr.mono fun _ hp => .inl hp),attrByte.equal fr eq⟩

end Kernel.Proofs.Direct.NicExec.Admin
