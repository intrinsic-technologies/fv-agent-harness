import Kernel.Proofs.FamilyVectorIOPlanSeg

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x y : View}

def Far (q : Addr) : Prop := q.toNat < 0x211000 ∨ (0x1240000 ≤ q.toNat ∧ q.toNat < 47 * 2^30)

theorem openField_high (j : Fin 128) :
    0x211000 ≤ (Transport.openFileAddr KernelLinkMap.pinned j.val + 16).toNat := by
  revert j
  decide +kernel

theorem headAddr_high (p : Fin 16) : 0x211000 ≤ (PrepCopy.Pipe.headAddr p).toNat := by
  revert p
  decide +kernel

theorem Far.stable (st : SysRead.Stack s) {q : Addr} (hq : Far q) : SysRead.stable s q := by
  have := st.lo
  have := st.hi
  unfold SysRead.stable Window
  unfold Far at hq
  omega

theorem Far.outside (st : SysRead.Stack s) {q : Addr} (hq : Far q) : SysRead.outside s i q := by
  refine ⟨hq.stable st,fun c => ?_⟩
  have b := (c6iMetalLayout_slotBounds i).1
  unfold PhysRange.contains at c
  unfold Far at hq
  omega

theorem effectFar (st : SysRead.Stack s) (eff : SysRead.ReadEffect i s ret x y) :
    Frame Far x.ram y.ram := by
  cases eff with
  | stopped r => exact r.frame.mono fun _ hq => hq.stable st
  | @regular j _ _ _ r =>
    refine r.frame.mono fun q hq => ⟨hq.outside st,fun win => ?_⟩
    have := openField_low j
    have := openField_high j
    unfold Window at win
    unfold Far at hq
    omega
  | @pipe j p _ _ _ _ r =>
    refine r.frame.mono fun q hq => ⟨hq.outside st,fun win => ?_⟩
    have := headAddr_low p
    have := headAddr_high p
    unfold Window at win
    unfold Far at hq
    omega

theorem residentAfter (st : SysRead.Stack s) (r : SysRead.Post i s ret x y)
    (ctx : SysRead.Resident x.ram i) : SysRead.Resident y.ram i := by
  have fr := effectFar st r.effect
  refine ⟨ctx.layout.frame (fr.mono fun q hq => ?_),ctx.tree.frame (fr.mono fun q hq => ?_),
    fun p hp => r.keep p (ctx.backed p hp),fun p hp => r.keep p (ctx.present p hp)⟩
  · unfold Direct.UserMap.layoutArea Window at hq
    unfold Far
    omega
  · have := BootPT.slot_bounds i
    unfold SlotInit.pages Window at hq
    unfold Far
    omega

theorem filesAfter (st : SysRead.Stack s) (r : SysRead.Post i s ret x y)
    (fs : Direct.FsRun.RuntimeTables w x.ram) (pool : Direct.HighCopy.PoolBacked x.ram) :
    Direct.FsRun.RuntimeTables w y.ram ∧ Direct.HighCopy.PoolBacked y.ram :=
  ⟨r.tables st fs,pool.keep r.keep⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO
