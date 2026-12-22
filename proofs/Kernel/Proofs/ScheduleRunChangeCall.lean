import Kernel.Proofs.NanoTimePickDriver
import Kernel.Proofs.ScheduleRunRecordSave

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i j : Fin 16} {x y z : View} {m : Ram} {pc ret arg : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem different_slot (i : Fin 16) :
    (slotNum i).setWidth 32 ≠ (slotNum (successor i)).setWidth 32 :=
  (by decide +kernel : ∀ u : Fin 16,
    (slotNum u).setWidth 32 ≠ (slotNum (successor u)).setWidth 32) i

omit [Kernel.Proofs.NetworkConfig] in
theorem successor_ne (i : Fin 16) : successor i ≠ i := by
  intro same
  have ne := different_slot i
  rw [same] at ne
  exact ne rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem call_scan_frame (call : AtCall j m pc ret arg y) : Frame OutsideScan m y.ram := by
  apply call.frame.mono
  intro p hp
  have out := hp.2
  unfold Window at out ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scan_owner : Inside OutsideScan 0x20d1f8 4 := by
  refine ⟨fpuOwner.1,fpuOwner.2.1,fun p lo hi => ⟨(fpuOwner.2.2 p lo hi).input,?_⟩⟩
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem select_save (h : NextSelection i x y)
    (owned : owner y.ram = (slotNum i).setWidth 32) :
    Cert 14 y (fun z => AtCall (successor i) y.ram 0x2074b0 0x201f88 (procAddr i) z ∧
      z.regs[15] = procAddr (successor i)) := by
  apply Cert.bind (m := 11) (take_slot h.pc h.ax)
  intro u idx
  apply Cert.bind (m := 6) (test_owner idx)
  intro v test
  have ne : owner y.ram ≠ (slotNum (successor i)).setWidth 32 := by
    rw [owned]
    exact different_slot i
  apply Cert.bind (m := 3) (owner_miss test h.tf h.sp ne)
  intro z miss
  exact save_call miss owned

structure SaveSite (i : Fin 16) (b : PlatformState) : Prop where
  pc : b.cpu.RIP = 0x2074b0
  sp : b.cpu.GPR[4] = 0x123ff18
  src : b.cpu.GPR[7] = procAddr i
  dst : b.cpu.GPR[15] = procAddr (successor i)
  saved : Locals (successor i) b.cpu.GPR
  word : memLoad b.cpu.external 0x123ff18 64 = 0x201f88

omit [Kernel.Proofs.NetworkConfig] in
theorem save_site (call : AtCall (successor i) m 0x2074b0 0x201f88 (procAddr i) y)
    (dst : y.regs[15] = procAddr (successor i)) (mt : Matches y (view b)) : SaveSite i b := by
  have regs : b.cpu.GPR = y.regs := mt.regs
  have rd : Inside Inputs 0x123ff18 8 := by direct_bounds
  exact ⟨mt.pc.trans call.pc,by rw [regs,call.sp],by rw [regs,call.src],by rw [regs,dst],
    regs.symm ▸ call.saved,(mt.mem.load (n := 64) rd).trans call.word⟩

theorem to_save (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1) :
    Resume.PlanCost e sig (KernelChecked w e sig) 52 k b (fun _ c =>
      Selected w e i c ∧ SaveSite i c ∧ Frame OutsideScan b.cpu.external c.cpu.external) := by
  refine (next_plan_driver (k := k) env sel atSched cur run).bind (m := 14) ?_
  rintro l a ⟨sa,_,_,picked,_,fr⟩
  have old : owner (view a).ram = (slotNum i).setWidth 32 :=
    (fr.load (n := 32) scan_owner).trans owned
  have proof := select_save picked old
  apply (sa.follow (k := l) (sig := sig) env proof (.refl _)
    (fun _ call => (held_call call.1 i).mono fun _ hp => .inl hp)).weaken
  rintro _ c ⟨sc,_,_,y,⟨call,dst⟩,mt⟩
  exact ⟨sc,save_site call dst mt,
    fr.trans ((call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1))⟩

theorem save_owner_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (loc : SaveSite i b) :
    Resume.PlanCost e sig (Registry.PC.protect (SaveLog w e sig i)) 2 k b (fun _ c =>
      Selected w e i c ∧ SavedReturn i (view b) 0x201f88 b.cpu.MXCSR (view c)) := by
  refine (save_selected_logged (k := k) env sel loc.pc loc.src).bind (m := 1) ?_
  rintro l a ⟨sa,ip,regs,image,fr⟩
  have pos : a.cpu.GPR[4] = 0x123ff18 := by rw [regs,loc.sp]
  have area := savedStack (a := 0x123ff18) i (by decide) (by decide)
  have stack : Inside Inputs a.cpu.GPR[4] 8 := by rw [pos]; exact area.mono fun _ hp => hp.1
  have rd : memLoad a.cpu.external a.cpu.GPR[4] 64 = 0x201f88 := by
    rw [pos,fr.load (n := 64) area,loc.word]
  refine (start_ret_at (sig := sig) (k := l) (P := SaveLog w e sig i) SaveLog.pause SaveLog.ret
    env sa.ready sa.kernel ip2074b4 ip (by decide) stack rd (by decide)).weaken ?_
  intro _ c back
  have sc := back.selected sa
  have mem : Frame Inputs a.cpu.external c.cpu.external :=
    back.stable.mono fun _ => Inputs.stable sc.ready.world
  have img : Frame (FxState.Save.region i) a.cpu.external c.cpu.external :=
    mem.mono fun _ hp => .inl (FxState.Save.region_workspace i hp)
  have eq : a.cpu.GPR = (view b).regs := regs
  exact ⟨sc,back.pc,back.sp.trans (by rw [eq]),eq ▸ back.keep,fr.trans (mem.mono fun _ hp => hp.1),
    (img.load (FxState.Save.region_part i 24 4 (by decide))).trans image⟩

theorem save_owner (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (loc : SaveSite i b) :
    Resume.PlanCost e sig (SaveCheck w e sig i) 2 k b (fun _ c =>
      Selected w e i c ∧ SavedReturn i (view b) 0x201f88 b.cpu.MXCSR (view c)) :=
  (save_owner_logged env sel loc (sig := sig) (k := k)).map fun _ _ _ _ _ r => r.1.1

omit [Kernel.Proofs.NetworkConfig] in
theorem saved_call {mx : BitVec 32} (loc : SaveSite i b)
    (back : SavedReturn i (view b) 0x201f88 mx y) :
    Cert 2 y (AtCall (successor i) y.ram 0x2074c0 0x201f90 (procAddr (successor i))) := by
  have stack : (view b).regs[4] = 0x123ff18 := loc.sp
  have sp : y.regs[4] = 0x123ff20 := by rw [back.sp,stack]; rfl
  exact restore_call back.pc sp ((back.keep 15 (by decide) (by decide)).trans loc.dst)
    (loc.saved.afterRet back.keep)

end Kernel.Proofs.Direct.SlotModel.Schedule
