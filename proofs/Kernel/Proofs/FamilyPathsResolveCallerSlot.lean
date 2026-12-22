import Kernel.Proofs.FamilyPathsResolveTracks
import Kernel.Proofs.FamilyPathsResolveLinkedPlan
import Kernel.Proofs.FamilyPathsSlotSegments
import Kernel.Proofs.FamilyPathsSlotGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {k n : Nat} {o : StepObs} {s ret : Addr} {i : Fin 16}
  {x : View} {Q : View → Prop}

theorem copyFollowS (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b)
    (seg : KernelState b) (same : HighCert.Matches (fun _ => False) x (view b))
    (stable : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (cert : CopyTrackS w n x Q) :
    Resume.PlanCost e sig (CopyTickS w e sig) n k b
      (fun _ => HighCert.KernelResult (fun _ => False) w e b Q) := by
  have plan := HighCert.ATrackS.follow (i := k) cert (fun _ _ h => h.elim) handler ready seg
    same stable Direct.HighCert.Policy.none trivial (fun q => physPause q)
  refine (plan.map (Q := CopyTickS w e sig) ?_).weaken fun h => h.2
  intro t a c o edge hit
  exact ⟨⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩,
    fun hb actual => HighCert.SlotEdgeK.protected hb actual edge hit.1.1.2.2 trivial⟩

theorem copyPlanS (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (seg : KernelState a) (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0) :
    ∃ m, Resume.PlanCost e sig (CopyTickS w e sig) (17+m) k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a (Copied (view a) s ret)) := by
  apply RunGuardCold.Cost.bindVariable (copyFollowS (k := k) handler ready seg
    (.refl _) (.refl _) (copyEntryS pc sp st))
  rintro j b ⟨rd,ks,keep,data,y,called,same,stable⟩
  obtain ⟨l,_,run⟩ := copyBodyS (w := w) called st target caller buf layout tree back slot
  refine ⟨l,(copyFollowS (k := j) handler rd ks same stable run).weaken ?_⟩
  rintro _ _ ⟨rd',ks',keep',data',post⟩
  exact ⟨rd',ks',keep.trans keep',data.trans data',post⟩

theorem Linked.resolvePlanS (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (seg : KernelState a) (hm : restricted w a.cpu.external)
    (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0)
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) (cwdOk : (Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CallTickS w e sig) cost k a
      (Linked.CallResult w e sig k a s ret) := by
  obtain ⟨m,pre⟩ := copyPlanS (k := k) handler ready seg pc sp st target
    caller buf layout tree back slot
  suffices ∃ l, Resume.PlanCost e sig (CallTickS w e sig) (17+m+l) k a
      (Linked.CallResult w e sig k a s ret) by
    obtain ⟨l,run⟩ := this
    exact ⟨17+m+l,by omega,run⟩
  apply RunGuardCold.Cost.bindVariable (pre.history.map (Q := CallTickS w e sig)
    fun _ _ _ _ _ hit => Or.inl hit)
  rintro j b ⟨span,_,rd,ks,keep,data,y,copy,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨l,tail⟩ := Linked.walkPlanX handler old rd ks keep data hb copy same.direct st caller buf
    name sep out low cwdOk parents
  exact ⟨l,tail.map fun _ _ _ _ _ hit => Or.inr hit⟩

theorem resolvePlanS (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e a) (seg : KernelState a) (hm : restricted w a.cpu.external)
    (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram i)
    (back : UserRun.SlotBacked (view a).ram i) (slot : i ≠ 0)
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) (cwdOk : (Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CallTickS w e sig) cost k a
      (CallResult w e sig k a s ret) := by
  obtain ⟨n,pos,plan⟩ := Linked.resolvePlanS (k := k) handler ready seg hm pc sp st target
    caller buf layout tree back slot name sep out low cwdOk parents
  exact ⟨n,pos,plan.weaken fun h => h.original⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
