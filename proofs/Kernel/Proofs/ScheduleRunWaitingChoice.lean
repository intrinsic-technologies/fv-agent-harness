import Kernel.Proofs.ScheduleRunIdleReturn
import Kernel.Proofs.ScheduleRunPeerChange
import Kernel.Proofs.ScheduleRunRoundSelf

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {b : PlatformState} {i u v : Fin 16} {addr ret : Addr} {x : View}

theorem IdleChosen.owner_same (p : IdleChosen v ret x)
    (owned : owner x.ram = (slotNum v).setWidth 32) :
    Cert 5 x (AtCurrent v x.ram) :=
  (test_owner p.index).weaken fun _ r => r.hit p.tf p.sp owned

theorem IdleChosen.same_root (p : IdleChosen v ret x)
    (owned : owner x.ram = (slotNum v).setWidth 32)
    (cur : current x.ram = (slotNum v).setWidth 32) :
    Cert 7 x (AtRestore v x.ram) := by
  apply Cert.bind (m := 2) (p.owner_same owned)
  intro y atCur
  exact (test_current atCur).weaken fun _ test => test.hit cur

theorem IdleChosen.owner_other (p : IdleChosen v ret x)
    (diff : owner x.ram ≠ (slotNum v).setWidth 32) :
    Cert 8 x (OwnerMiss v x.ram) := by
  apply Cert.bind (m := 3) (test_owner p.index)
  intro y test
  exact owner_miss test p.tf p.sp diff

theorem IdleChosen.owner_empty (p : IdleChosen v ret x)
    (empty : owner x.ram = 0xffffffff) :
    Cert 10 x (AtCall v x.ram 0x2074c0 0x201f90 (procAddr v)) := by
  have diff : owner x.ram ≠ (slotNum v).setWidth 32 := by
    have neq := slot_found v
    rw [neq_branch] at neq
    rw [empty]
    exact Ne.symm (by simpa using neq)
  apply Cert.bind (m := 2) (p.owner_other diff)
  intro y miss
  exact miss.restore empty

theorem IdleChosen.save_before_load (p : IdleChosen v ret x)
    (old : owner x.ram = (slotNum u).setWidth 32) (ne : u ≠ v) :
    Cert 11 x (fun y => AtCall v x.ram 0x2074b0 0x201f88 (procAddr u) y ∧
      y.regs[15] = procAddr v) := by
  have diff : owner x.ram ≠ (slotNum v).setWidth 32 := by
    rw [old]
    exact slot_different ne
  apply Cert.bind (m := 3) (p.owner_other diff)
  intro y miss
  exact save_call miss old

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.Schedule.IdleChosen.owner_same
registry_journal SlotModel.Schedule.IdleChosen.same_root
registry_journal SlotModel.Schedule.IdleChosen.owner_other
registry_journal SlotModel.Schedule.IdleChosen.owner_empty
registry_journal SlotModel.Schedule.IdleChosen.save_before_load
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {b : PlatformState} {i u v : Fin 16} {addr ret : Addr} {x : View}

variable [Kernel.Proofs.NetworkConfig]

theorem IdleChosen.keep_owner (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (h : IdleChosen i ret (view b))
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (run : stateWord b.cpu.external i = 1) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 7 k b
      (fun l c => SameSlot w e sig i ret l b c ∧ Frame Inputs b.cpu.external c.cpu.external) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.IdleChosen.same_root h owned cur
  apply (sel.followLogged (k := k) (sig := sig) env cert (.refl _)
    (fun _ out => by rw [out.ram]; exact Frame.refl _)).history.weaken
  rintro l c ⟨path,lo,sc,kept,data,y,out,mt⟩
  have fr : Frame Inputs b.cpu.external c.cpu.external := by
    have same := mt.mem
    rw [out.ram] at same
    exact same
  have full := ScanFrame.ofBlock sel.ready (Logged.span path) (by omega)
    sc.ready sc.kernel kept data (fr.mono fun _ hp => hp.1)
  exact ⟨⟨full,sc,out.matched mt,(full.frame.load (n := 64) scan_outer).trans h.outer,
    (stateWord.frame fr i).trans run,Logged.mxcsr path⟩,fr⟩

theorem IdleChosen.load_unowned (env : EnvValid c6iMetalLayout e) (h : Ready w e b) (s : KernelState b)
    (p : IdleChosen v ret (view b))
    (empty : owner b.cpu.external = 0xffffffff) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 10 k b
      (fun l c => ScanFrame w e sig l b c ∧ LoadSite v c ∧
        memLoad c.cpu.external 0x123ff48 64 = ret) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.IdleChosen.owner_empty p empty
  apply (Logged.follow (i := k) (kernelHandler env) h s cert (.refl _)).history.weaken
  rintro l c ⟨path,lo,hc,sc,kept,data,y,call,mt⟩
  have fr : Frame OutsideScan b.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  exact ⟨ScanFrame.ofBlock h (Logged.span path) (by omega) hc sc kept data fr,
    load_site call mt,(fr.load (n := 64) scan_outer).trans p.outer⟩

theorem IdleChosen.prepare_peer (env : EnvValid c6iMetalLayout e)
    (ready : Ready w e b) (kernel : KernelState b)
    (p : IdleChosen v ret (view b))
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) :
    Resume.PlanCost e sig (Logged e sig (SaveCheck w e sig u)) 15 k b
      (fun _ c => PeerLoad w e u v b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.IdleChosen.save_before_load p owned ne
  have first := Logged.follow (i := k) (sig := sig) (kernelHandler env) ready kernel cert (.refl _)
  refine (Logged.lift (Q := SaveCheck w e sig u) first.history
    (fun step => .inl step)).bind (m := 4) ?_
  rintro l a ⟨path,_,ha,sa,ka,da,_,⟨call,dst⟩,mt⟩
  have fr : Frame OutsideScan b.cpu.external a.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  apply (save_to_peer (sig := sig) (k := l) env ha sa (saving_site call dst mt)
    (Logged.mxcsr path mx)).weaken
  exact fun post => post.extend ka da fr

theorem IdleChosen.peer_from_pick (env : EnvValid c6iMetalLayout e) (sel : Selected w e i b)
    (pick : IdleChosen v ret (view b)) (prior : UserRun.Prior sig k b)
    (owned : owner b.cpu.external = (slotNum u).setWidth 32) (ne : u ≠ v)
    (diff : current b.cpu.external ≠ (slotNum v).setWidth 32)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (fx : FxState.ValidSlot b.cpu.external v)
    (root : memLoad b.cpu.external (fieldAddr v 728) 64 = c6iMetalLayout.slotPml4 v)
    (fs : memLoad b.cpu.external (fieldAddr v 736) 64 = addr) (low : addr.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig u)) 42 k b
      (fun l c => PeerChanged w e sig u v ret addr l b c) := by
  let post := fun (_ : Nat) (c : PlatformState) =>
    ∃ a, PeerLoad w e u v b a ∧ Loaded w e v addr a c ∧ FxState.ValidMXCSR c.cpu.MXCSR
  have plan : Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig u)) 42 k b post := by
    have early := IdleChosen.prepare_peer (sig := sig) (k := k) env sel.ready sel.kernel pick owned ne mx
    refine (Logged.lift (Q := ChangeDetail w e sig u) early (fun step => .inl step)).bind
      (m := 27) ?_
    intro j a out
    have dest := out.target sel ne diff fx root fs low
    have last := install_slot_logged (sig := sig) (k := j) env out.ready out.kernel out.site dest
    apply (Logged.lift (Q := ChangeDetail w e sig u) last (fun step => .inr step)).weaken
    exact fun h => ⟨a,out,h⟩
  apply (carry_prior plan.history prior).weaken
  rintro l c ⟨⟨path,_,a,early,res,good⟩,now⟩
  exact peer_finish env sel pick.outer (Logged.span path) early res good now

end Kernel.Proofs.Direct.SlotModel.Schedule
