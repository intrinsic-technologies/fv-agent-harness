import Kernel.Proofs.FamilyExecCommitCopyVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackPages StackRegs)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t cost : Nat} {ip p va src len ret : Addr}
  {o : StepObs} {m u : Ram} {Q : View → Prop}

def ExecStackLocal (p : Addr) : Prop := ExecMapLocal p ∨ BootPT.area p

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecStackLocal.input (hp : ExecStackLocal p) : Inputs p :=
  hp.elim ExecMapLocal.input Direct.Inputs.tables

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecStackLocal.leaf (hp : ExecLeafBytes p) : ExecStackLocal p := by
  rcases hp with h | h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inr h
  · exact .inl (.inl (.inr (.inr (.inl h))))
  · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem execStackWrite (v : Addr) (atSlot : p = 0x123fe48 ∨ p = 0x123fe60) :
    Frame ExecStackLocal m (memStore m p v) := by
  have pos : p.toNat = 0x123fe48 ∨ p.toNat = 0x123fe60 := by
    rcases atSlot with rfl | rfl <;> decide
  have other := execLeafStore (m := m) (p := p) v (by omega) (by omega) (.refl _)
  rintro q (h | h)
  · exact execMapWrite v atSlot q h
  · exact other q (.inr (.inr (.inl h)))

omit [Kernel.Proofs.NetworkConfig] in
theorem execLocalSize : Inside ExecMapLocal 0x210b18 8 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  refine .inl (.inr (.inr (.inl (.inl ?_))))
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execStackSize : Inside ExecStackLocal 0x210b18 8 :=
  execLocalSize.mono fun _ => .inl

def ExecStackTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => ExecLeafTick w e sig k c d o ∨ ExecCopyTick i w e sig k c d o

theorem ExecStackTick.strong (h : ExecStackTick i w e sig k c d o) (b : PlatformState) :
    StrongTick w e sig b k c d o :=
  h.elim (fun s => StrongTick.avoid s.1 Direct.NetRun.DenialVisit.Widen.roles b)
    fun s => ExecCopyTick.strong s b

structure ExecStackState (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n t : Nat) (d : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a t d where
  pages : StackPages i 256 d.cpu.external
  origin : ∃ l f, ExecMapped w e sig b i j a n l f ∧ Frame ExecMapLocal f.cpu.external d.cpu.external

theorem ExecMapped.stack (v : ExecMapped w e sig b i j a n t d) :
    ExecStackState w e sig b i j a n t d :=
  ⟨v.toExecKernelVisit,v.pages,t,d,v,.refl _⟩

theorem ExecStackState.saved (v : ExecStackState w e sig b i j a n t d) :
    ∃ rs m, ExecSaved rs m d.cpu.external := by
  obtain ⟨_,_,h,fr⟩ := v.origin
  obtain ⟨rs,m,sv⟩ := h.saved
  exact ⟨rs,m,sv.keep (fr.mono fun _ hp => .inl (.inr (.inr (.inl hp))))⟩

theorem ExecStackState.args (v : ExecStackState w e sig b i j a n t d) :
    ExecPre.ExecArgs d.cpu.external := by
  obtain ⟨_,_,sv⟩ := v.saved
  exact sv.args

theorem ExecStackState.advance (v : ExecStackState w e sig b i j a n t d)
    (next : ExecKernelVisit w e sig b i j a l f)
    (fr : Frame ExecMapLocal d.cpu.external f.cpu.external)
    (pg : Frame (SlotInit.pages i) d.cpu.external f.cpu.external) :
    ExecStackState w e sig b i j a n l f := by
  obtain ⟨q,z,h,old⟩ := v.origin
  exact ⟨next,v.pages.frame pg,q,z,h,old.trans fr⟩

theorem ExecStackState.leafPlan (v : ExecStackState w e sig b i j a n t d)
    (hb : Booted pin w e b) (proof : Registry.PC.PhysicalJournal.Cert cost (view d) Q)
    (keep : ∀ {z}, Q z → Frame ExecStackLocal d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d (fun l f =>
      ExecStackState w e sig b i j a n l f ∧ Frame ExecStackLocal d.cpu.external f.cpu.external ∧
        ∃ z, Q z ∧ Matches z (view f)) := by
  have plan := v.toExecKernelVisit.leafPlan hb proof fun h =>
    (keep h).mono fun _ hp => ExecStackLocal.leaf hp
  apply (plan.map (Q := ExecStackTick i w e sig) fun _ _ _ _ _ h => .inl h).weaken
  intro l f out
  obtain ⟨z,h,mt⟩ := out.result
  have fr := (keep h).trans (mt.mem.mono fun _ hp => ExecStackLocal.input hp)
  exact ⟨v.advance out.toExecKernelVisit (fr.mono fun _ hp => .inl hp)
    (fr.mono fun q hp => .inr (Direct.UserState.pages_area i q hp)),fr,z,h,mt⟩

theorem ExecStackState.copyPlan (v : ExecStackState w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : ExecStackCopy i va src len ret (view d))
    (low : ret.toNat < 2^30) (buf : Direct.RoleLoader.ArgBuffer src len) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d (fun l f =>
      ExecStackState w e sig b i j a n l f ∧ ExecCopyVisit w e sig b i j a va src len ret t d l f) := by
  obtain ⟨cost,pos,plan⟩ := v.toExecKernelVisit.copyVisitPlan cut hb call low buf
  refine ⟨cost,pos,(plan.map (Q := ExecStackTick i w e sig) fun _ _ _ _ _ h => .inr h).weaken ?_⟩
  exact fun out => ⟨v.advance out.toExecKernelVisit out.frame out.result.pages,out⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
