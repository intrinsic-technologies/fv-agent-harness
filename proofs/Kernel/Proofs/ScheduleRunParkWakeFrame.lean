import Kernel.Proofs.AssemblySlicePeerBase
import Kernel.Proofs.FlowCertAssemblyPeerStatus
import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.ProcessRunSurvivors
import Kernel.Proofs.ScheduleRunWakeFrame
import Kernel.Proofs.SysTransitionRetryWrite

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerFrame PeerReply PeerImage PeerStatus UserResources)
open SlotModel.Schedule (stateWord owner ParkedBytes HeldBytes wakeRam WakeOutside wake_outside
  mode_nat)
open SlotModel.SysTransition (raxCell rax_nat rax_field AnswerWords RestoreRoot rootAddr)
open Schedule (procTF procTF_nat cell)
open ProcessRun (fieldAddr field_nat lm)
open SlotModel.ProcessRun.Orphan (frame_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

namespace ParkWake
variable {m d : Ram} {r old : Addr} {v i : Fin 16} {t : View}

theorem run (fr : Frame Inputs (wakeRam m v r) d) : stateWord d v = 1 := by
  unfold stateWord
  rw [fr.load (n := 32) ((ParkedBytes.state v).mono fun _ hp => hp.input)]
  exact read_back _ _ 1#32 rfl (by decide)

theorem answer (fr : Frame Inputs (wakeRam m v r) d) (words : AnswerWords v t old m) :
    AnswerWords v t r d := by
  have ra := rax_nat v
  have st := field_nat v (off := 688) (by decide)
  have tf := procTF_nat v
  have write : AnswerWords v t r (memStore m (raxCell v) r) := by
    intro k hk
    by_cases ax : k = 14
    · subst k
      rw [rax_field,ite_eq_left rfl]
      exact WordAt.write _ _ _
    have saved := words k hk
    rw [ite_eq_right ax] at saved ⊢
    apply saved.past
    have ck : (cell (procTF v) k).toNat = (procTF v).toNat + 8*k := addr_sum _ _ (by omega)
    unfold Separate
    omega
  have kept : Frame (fun p => ¬ Window (fieldAddr v 688).toNat 4 p)
      (memStore m (raxCell v) r) (wakeRam m v r) :=
    Frame.afterWrite _ _ 1#32 (.refl _) (by omega) (fun _ hp lo hi => hp ⟨lo,hi⟩)
  refine AnswerWords.transfer ?_ fr
  intro k hk
  apply (write k hk).frame kept
  intro j hj
  have ck : (cell (procTF v) k).toNat = (procTF v).toNat + 8*k := addr_sum _ _ (by omega)
  have byteAddr := addr_sum (cell (procTF v) k) j (by omega)
  unfold Window
  rw [byteAddr,ck,tf,st]
  omega

theorem reply (fr : Frame Inputs (wakeRam m v r) d) (src : PeerReply m v) :
    PeerReply d v := by
  obtain ⟨t,old,words⟩ := src.words
  refine ⟨?_,t,r,answer fr words⟩
  refine Eq.trans ((wake_outside fr).load (n := 32) ?_) src.mode
  have h := ParkedBytes.mode v
  refine ⟨h.1,h.2.1,fun p lo hi => ⟨(h.2.2 p lo hi).input,?_⟩⟩
  have := mode_nat v
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold Window
  omega

theorem field (v i : Fin 16) {off len : Nat} (lo : 724 ≤ off) (hi : off + len ≤ 744) :
    Inside (WakeOutside v) (fieldAddr i off) len := by
  have area := ProcessRun.field_workspace i (off := off) (n := len) (by omega)
  refine ⟨area.1,area.2.1,fun p a b => ⟨.inl (area.2.2 p a b),?_⟩⟩
  have := field_nat i (off := off) (by omega)
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold Window
  by_cases eq : i.val = v.val <;> omega

theorem fx (fr : Frame (WakeOutside v) m d) (i : Fin 16) :
    Frame (FxState.Save.region i) m d := by
  apply fr.mono
  intro p hp
  have bounds := FxState.Save.region_bounds i hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨Nat.le_trans (by decide) bounds.1,bounds.2⟩),?_⟩
  have := FxState.slot_nat i
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold FxState.Save.region Window at hp
  unfold Window
  by_cases eq : i.val = v.val <;> omega

theorem other (fr : Frame (WakeOutside v) m d) (ne : i ≠ v) :
    PeerFrame i m d := by
  refine ⟨fr.mono (fun _ hp => WakeOutside.held ne hp),fx fr i,?_⟩
  intro off word
  exact fr.load (n := 64) (field v i (off := off) (by omega) (by omega))

theorem image (fr : Frame (WakeOutside v) m d) (src : PeerImage m i) :
    PeerImage d i := by
  refine ⟨(fr.load (n := 64) (field v i (off := 728) (by decide) (by decide))).trans src.root,
    ?_,src.fx.frame (fx fr i)⟩
  rw [fr.load (n := 64) (field v i (off := 736) (by decide) (by decide))]
  exact src.fsLow

theorem live {x y : PlatformState} (fr : Frame Inputs (wakeRam x.cpu.external v r) y.cpu.external)
    (wait : stateWord x.cpu.external v = 2) (i : Fin 16) :
    Transport.live lm y i ↔ Transport.live lm x i := by
  rw [frame_live (c := y) (.refl _) i,frame_live (c := x) (.refl _) i]
  change (stateWord y.cpu.external i = 1 ∨ stateWord y.cpu.external i = 2) ↔
    stateWord x.cpu.external i = 1 ∨ stateWord x.cpu.external i = 2
  by_cases eq : i = v
  · subst i
    exact iff_of_true (.inl (run fr)) (.inr wait)
  have same : stateWord y.cpu.external i = stateWord x.cpu.external i :=
    (other (wake_outside fr) eq).state
  rw [same]

theorem low (v : Fin 16) {p : Addr} (lo : 0x20d000 ≤ p.toNat) (hi : p.toNat < 0x20d210) :
    WakeOutside v p := by
  refine ⟨FsRun.Records.input ⟨lo,by omega⟩,?_⟩
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold Window
  omega

theorem restore {u : Option (Fin 16)} (fr : Frame (WakeOutside v) m d)
    (root : RestoreRoot m u) (img : UserState.Image d) : RestoreRoot d u := by
  refine root.carry fr ?_ ?_ (Schedule.installed_of_image img _)
  · exact ⟨by decide,by decide,fun _ a b => low v (Nat.le_trans (by decide) a)
      (Nat.lt_of_lt_of_le b (by decide))⟩
  cases u with
  | none =>
    exact ⟨by decide,by decide,fun _ a b => low v (Nat.le_trans (by decide) a)
      (Nat.lt_of_lt_of_le b (by decide))⟩
  | some j => exact field v j (off := 728) (by decide) (by decide)

theorem owned (fr : Frame (WakeOutside v) m d) : owner d = owner m :=
  fr.load (n := 32) (a := 0x20d1f8) ⟨by decide,by decide,fun _ a b =>
    low v (Nat.le_trans (by decide) a) (Nat.lt_of_lt_of_le b (by decide))⟩

theorem tables (fr : Frame (WakeOutside v) m d) : Frame FsRun.TableBytes m d := by
  apply fr.mono
  intro p hp
  refine ⟨hp.records.input,?_⟩
  have := hp.away v
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold Window
  omega

theorem boot (fr : Frame (WakeOutside v) m d) : Frame BootPT.area m d := by
  apply fr.mono
  intro p hp
  refine ⟨HeldBytes.input (i := v) (.inl hp),?_⟩
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold BootPT.area at hp
  unfold Window
  omega

theorem driver (fr : Frame (WakeOutside v) m d) : Frame RunService.DriverWord m d := by
  apply fr.mono
  intro p hp
  refine ⟨hp.input,?_⟩
  have := hp.range
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold Window
  omega

end ParkWake

end Kernel.Proofs.Direct.RunGuardCold
