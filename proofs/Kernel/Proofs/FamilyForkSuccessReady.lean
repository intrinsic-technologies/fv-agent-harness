import Kernel.Proofs.FamilyForkSuccessPeers

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall
  ForkNM ForkScratch SuccNM SuccScratch OfileRefs trapWord slotNum)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k n l : Nat} {i : Fin 16} {ip : Addr} {rs : Regs}

theorem fileBytes_records {q : Addr} (hq : Registry.fileBytes q) : FsRun.Records q := by
  unfold FsRun.Records
  rcases hq with ⟨j,hw⟩ | hr
  · have := j.isLt
    unfold Window at hw
    omega
  · omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem successParentFx {c : Fin 16} {x z : View} (live : ForkLive w rs i c x z)
    (ok : Direct.UserImage.acceptable (copyRam x.ram) i c) (ne : i ≠ c) :
    Frame (FxState.Save.region i) x.ram z.ram := by
  obtain ⟨y,t,eq,⟨z',⟨y',post,res⟩,_,tram⟩,mt,_⟩ := live
  have hs : ∃ y2 z2 bp, ForkStages rs i c y' y2 z2 bp z' := by
    rcases res with ⟨_,_,s⟩ | ⟨bad,_,_⟩
    · exact s
    · rw [eq] at bad
      exact (bad ok).elim
  obtain ⟨y2,z2,bp,st⟩ := hs
  have done := st.done
  have hc := c.isLt
  have hi := i.isLt
  have dc : i.val ≠ c.val := fun e => ne (Fin.ext e)
  have cnt := Direct.UserImage.counter_nat c
  have lt := (SlotInit.bounds c 3 (by decide)).1
  have sb := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
  have ra := SysTransition.rax_nat i
  intro q hq
  have rg := SysTransition.region_nat i hq
  have inp : Inputs q := Workspace.input (.inl ⟨by omega,by omega⟩)
  have store : Frame (fun q : Addr => ¬ Window (SysTransition.raxCell i).toNat 8 q) z'.ram
      (memStore z'.ram (SysTransition.raxCell i) z'.regs[0]) :=
    Frame.afterWrite _ _ _ (Frame.refl _) (by omega) (fun q hq lo hi => hq (by unfold Window; omega))
  rw [mt.mem q inp,tram]
  refine (store q (by unfold Window; omega)).trans ?_
  rw [done.ram]
  refine (tailFrame st.diff st.small st.bound q ⟨?_,?_,?_,?_⟩).trans
    ((st.root.frame q ⟨?_,?_⟩).trans ((st.child.frame q ⟨?_,?_,?_⟩).trans
      ((post.frame q ⟨?_,?_,?_,?_⟩).trans ?_)))
  all_goals first
    | (unfold Window; by_cases h : i.val ≤ c.val <;> omega)
    | (rintro ⟨j,hw⟩; have := j.isLt; unfold Window at hw; omega)
    | (unfold Direct.UserImage.scratch Window; omega)
    | (unfold Direct.UserMap.leaves Window; omega)
    | (intro hs; have := hs.1; omega)
    | (rw [cnt]; unfold Window; by_cases h : i.val ≤ c.val <;> omega)
    | skip
  rw [eq]
  exact call_frame _ _ q (by unfold awayCall Window; omega)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
