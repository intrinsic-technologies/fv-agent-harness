import Kernel.Proofs.ProcessFileRegularCount
import Kernel.Proofs.ProcessFileRegularBoot
import Kernel.Proofs.RoleLoaderCwd
import Kernel.Proofs.RegistryPCWipeHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions
open Assembly.Slice RunGuardCold KeyHandoff Registry
open RoleLoader.Cwd (Own)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem start : AtStart account := by
  intro w e sig b n hb first
  let m := (traceWith e sig b n).cpu.external
  let home (r : Ram) := ∀ i : Fin 16, i.val < 3 → (RoleLoader.Cwd.word r i).toNat < 4
  have move {r t : Ram} {P : Addr → Prop} (old : home r) (fr : Frame P r t)
      (keep : ∀ i : Fin 16, i.val < 3 → ∀ p, Own i p → P p) : home t := by
    intro i lt
    rw [Own.load fr (keep i lt)]
    exact old i lt
  let firstHome : Resume.Post := fun k c =>
    Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k ∧ home c.cpu.external
  have reportHome {i j : Nat} {up : Bool} {x y : PlatformState}
      (out : RunGuardCold.AdminReported w e sig b i x up j y) :
      Resume.Plan e sig (Assembly.Tick w e sig b) j y firstHome := by
    obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
    have steps := (out.stage.traced (b₀ := b) rfl covered_zero).2.2
    have logs : KeyHandoff.Journals e sig b j := fun u lt => (steps u (Nat.zero_le _) lt).1.2.1
    obtain ⟨seg,sys,dbg⟩ := out.cpu.boot hb
    have pos := exit.done.pos
    apply (LoaderBoundary.ColdEvidence.handoff hb.1
      (RoleLoader.Cwd.imagePlan exit hb (ret.start hb).bp out.strings)
      exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
      pos.atIndex pos.covered out.before out.tables).bind
    rintro s c ⟨arr,call,rest,span,covered,atS,pc,tables⟩
    have hand : LoaderBoundary.AtHandoff w e sig b j y s c :=
      ⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atS,pc,tables⟩
    have pre : home c.cpu.external := by
      obtain ⟨⟨linked,_,_,⟨_,vals⟩,_,fr⟩,_⟩ := arr
      refine move ?_ fr (fun _ lt _ hp =>
        RoleLoader.InitialBytes.stable linked.cpu.world (Own.initial hp lt))
      intro v lt
      rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 by omega) with h | h | h
      · obtain rfl : v = 0 := Fin.ext h
        rw [vals.1]; decide
      · obtain rfl : v = 1 := Fin.ext h
        rw [vals.2.1]; decide
      · obtain rfl : v = 2 := Fin.ext h
        rw [vals.2.2]; decide
    apply (hand.install hb (stageFrame hb out.stage) exit.ready pos.atIndex pos.covered
      exit.done.status out.mac out.hist).plan.bind
    intro u a input
    apply (Registry.Wipe.fromHandoff hb pos.atIndex hand input seg pos.prior logs sys dbg
      out.device).plan.weaken
    rintro l z ⟨_,_,_,_,_,_,_,launch,keep,_⟩
    refine ⟨launch.entry.1,?_⟩
    obtain ⟨_,_,_,_,_,_,startup,trace⟩ := launch.via
    refine move (move (move pre keep ?_) startup.frame ?_) trace.frame ?_
    · exact fun _ lt _ hp => RoleLoader.InitialBytes.console hb.1 (Own.initial hp lt)
    · exact fun _ lt _ hp => Own.startup hp lt
    · exact fun _ lt _ hp => Own.launch hp lt
  have plan : Resume.Plan e sig (Assembly.Tick w e sig b) 0 b firstHome := by
    apply (BootPair.resetPlan hb sig).bind
    intro i x reset
    rcases reset.cases with ⟨_,_,go⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
    · apply (reset.armedTick hb go).plan.bind
      intro _ _ armed
      apply (RunGuardCold.adminPath hb sig armed).bind
      rintro _ _ ⟨_,entry,cpu,stage⟩
      exact (entry.run hb cpu stage).bind fun out => reportHome out
    apply (reset.offline hb report.pc).bind
    intro j y out
    obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
    obtain ⟨mac,hist,_⟩ := reportMac hb out
    have cur := out.reset.post.2.2.2.2.1
    have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
      (cur.beforeTx hb) out.device
    have dev := (DmaRun.BootDevice.offline init).report hb exit.done
    have cpu := out.path.fold (fun _ v => WipeCpu b.cpu v.cpu) (resetCpu hb out.reset)
      (fun _ _ _ _ prev _ step => prev.trans (LoaderBoundary.reportCpu step.1))
    exact reportHome (i := i) (x := x) (up := false)
      ⟨out.caller,out.path,out.strings.ready out.reset.post.strings,out.before,out.tables,
        mac,hist,dev,cpu,offlineStage hb out⟩
  have dirs : home m := by
    obtain ⟨_,_,path,_,seen,found⟩ := KeyHandoff.before_user plan.toPrefix (b := b)
      rfl covered_zero (fun step => step.kernel) (Nat.zero_le n) first.1
    obtain rfl := seen.unique first
    unfold m
    rw [(path.traced (b₀ := b) rfl covered_zero).2.1]
    exact found
  refine ⟨(initialOccupied hb first).root,?_⟩
  intro u hi
  have free : inoId m u.val = 0 := (checkedFirst hb first).free _ hi u.isLt
  refine ⟨fun nz => (nz free).elim,?_⟩
  have noDesc (k : Description) : desc m u k ≤ 0 := by
    have none := initialTags hb first k
    unfold desc
    exact Nat.le_of_eq (ite_eq_right (fun ok => ok.2.1.elim none.1 none.2))
  have noDir (i : Fin 16) : dir m u i ≤ 0 := by
    unfold dir
    apply Nat.le_of_eq
    apply ite_eq_right
    rintro ⟨active,obj⟩
    by_cases lt : i.val < 3
    · have small : (SlotModel.ProcessRun.cwd m i).toNat < 4 := dirs i lt
      omega
    have src := Assembly.Slice.installedAtFirst hb (RunGuardCold.adminPath hb sig) first
    have state := src.2.1.2.first.topology.2.2.1 i
    rw [ite_eq_right lt] at state
    have zero : SlotModel.Schedule.stateWord m i = 0 := by
      unfold SlotModel.Schedule.stateWord m
      rw [ProcessRun.field_load _ i (off := 688) (by decide)]
      exact congrArg UInt32.toBitVec state
    rw [zero] at active
    exact absurd active (by decide)
  have a := upper (desc m u) 0 noDesc 128 (Nat.le_refl _)
  have bnd := upper (dir m u) 0 noDir 16 (Nat.le_refl _)
  change 0 < count m u → _
  unfold count
  omega

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
