import Kernel.Proofs.NicAdminReadControl
import Kernel.Proofs.RunServiceRxEmpty
import Kernel.Proofs.EgressRunBar
import Kernel.Proofs.RunMacEarly
import Kernel.Proofs.DmaCold

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {q : Probe} {b c : PlatformState} {e : PlatformEnv} {o : StepObs}

structure NoTraffic (d : Ena.Device) : Prop where
  tx : d.tx = none
  rx : d.rx = none
  pool : d.ctrl.rxPool = []
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = []
  pendingRx : d.ctrl.pendingRx = none

theorem ResetPhase.quiet (r : ResetPhase) : NoTraffic r.device := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Probe.Poll.quiet (p : q.Poll cfg d m) : NoTraffic d := by
  rcases p.state with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨q.phase.quiet.tx,q.phase.quiet.rx,rfl,rfl,rfl,rfl⟩
  · exact q.phase.quiet

private theorem repair_response (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat}
    (limit : off + 4 ≤ Reg.mmioResp) :
    (Shadow.repair s off).nic = s.nic ∧ Frame responseArea s.ram (Shadow.repair s off).ram := by
  unfold Shadow.repair
  split
  · exact ⟨rfl,Frame.refl _⟩
  · have bound : off + 4 ≤ barSize := Nat.le_trans limit (by decide : Reg.mmioResp ≤ barSize)
    exact ⟨(Shadow.write s bound _).1,response_setReg s limit _⟩

private theorem after_control_io (i : Ena.Input)
    (quiet : NoTraffic (serviceControl
      ((barEvents cfg m).foldl handle (beginStep cfg d m)) i).nic) :
    let a := serviceControl ((barEvents cfg m).foldl handle (beginStep cfg d m)) i
    let out := applyBar0Writes cfg d m i
    out.nic = a.nic ∧ Frame responseArea a.ram out.ram ∧ out.txFrames = [] := by
  let a := serviceControl ((barEvents cfg m).foldl handle (beginStep cfg d m)) i
  let p := prepareService cfg d m i (barEvents cfg m)
  have idle : finishRx a i = a := by
    simp only [finishRx,show a.nic.ctrl.pendingRx = none from quiet.pendingRx]
  have post : p.nic = a.nic ∧ Frame responseArea a.ram p.ram := by
    unfold p prepareService
    dsimp only
    rw [idle]
    let v := Shadow.repair a Reg.ver
    let u := Shadow.repair v Reg.ctrlVer
    obtain ⟨dv,fv⟩ := repair_response a (off := Reg.ver) (by decide)
    obtain ⟨du,fu⟩ := repair_response v (off := Reg.ctrlVer) (by decide)
    obtain ⟨dev₁,fr₁⟩ := repair_response u (off := Reg.caps) (by decide)
    obtain ⟨dev₂,fr₂⟩ := repair_response (Shadow.repair u Reg.caps) (off := Reg.devSts) (by decide)
    obtain ⟨dev₃,fr₃⟩ := repair_response (Shadow.repair (Shadow.repair u Reg.caps) Reg.devSts)
      (off := Reg.acqTail) (by decide)
    exact ⟨dev₃.trans (dev₂.trans (dev₁.trans (du.trans dv))),
      fv.trans (fu.trans (fr₁.trans (fr₂.trans fr₃)))⟩
  have tx : serviceTx p i = p := by
    have hold : NoTraffic p.nic := post.1.symm ▸ quiet
    simp only [serviceTx,hold.tail,completeTx,hold.pending]
  change (serviceTx p i).nic = a.nic ∧ Frame responseArea a.ram (serviceTx p i).ram ∧
    (serviceTx p i).txFrames.reverse = []
  rw [tx]
  have empty : p.txFrames = [] := EgressRun.prepare_frames ..
  exact ⟨post.1,post.2,by rw [empty,List.reverse_nil]⟩

theorem after_control (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m)
    (safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb) :
    let a := serviceControl (o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m))
      (e.nicInput b.stepNum)
    NoTraffic a.nic →
    c.nic.dev = a.nic ∧ Frame responseArea a.ram c.cpu.external ∧
      (b.nic.dev.tx = none ∧ b.nic.dev.rx = none → RunMac.Silent b c o) ∧
      Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have mem := Option.some.inj (retired.symm.trans bus.ram)
  subst m
  let i := e.nicInput b.stepNum
  let a := serviceControl ((barEvents b.nic.cfg t.external.ram).foldl handle
    (beginStep b.nic.cfg b.nic.dev t.external.ram)) i
  let io := applyBar0Writes b.nic.cfg b.nic.dev t.external.ram i
  let out := deliverAsyncRx b.nic.cfg io.nic io.ram (e.rxFrames b.stepNum) i
  dsimp only
  intro post
  have info : io.nic = a.nic ∧ Frame responseArea a.ram io.ram ∧ io.txFrames = [] :=
    after_control_io i post
  have quiet : NoTraffic io.nic := info.1.symm ▸ post
  have rx : out = beginStep b.nic.cfg io.nic io.ram := rx_empty_async quiet.pool _ _ _ _
  refine ⟨(congrArg Kernel.Proofs.Checked.Ena.Step.nic rx).trans info.1,?_,
    (fun prev => ⟨info.2.2,congrArg Kernel.Proofs.Checked.Ena.Step.rxFrames rx,safe,prev,?_⟩),rearmed e b t⟩
  · change Frame responseArea a.ram out.ram
    rw [rx]
    exact info.2.1
  · change out.nic.tx = none ∧ out.nic.rx = none
    rw [rx]
    exact ⟨quiet.tx,quiet.rx⟩

namespace Probe

private theorem after_read (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (before : NoTraffic b.nic.dev)
    (safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb)
    (p : q.Poll b.nic.cfg
      (o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m)).nic
      (o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m)).ram) :
    q.Poll c.nic.cfg c.nic.dev c.cpu.external ∧
    ((o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m)).nic = q.phase.device →
      c.nic.dev = q.phase.device) ∧
    RunMac.Silent b c o ∧ Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  obtain ⟨out,keep⟩ := p.control dma (e.nicInput b.stepNum)
  obtain ⟨dev,fr,silent,armed⟩ := after_control step retired safe out.quiet
  have eq : c.nic.cfg = b.nic.cfg := by
    obtain ⟨_,_,rfl,_⟩ := retired_iff.mp step
    rfl
  refine ⟨?_,fun h => dev.trans (keep h),silent ⟨before.tx,before.rx⟩,armed⟩
  rw [eq,dev]
  exact out.frame fr

theorem Poll.step (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (p : q.Poll b.nic.cfg b.nic.dev m) (none : o.mmioWrites = []) :
    q.Poll c.nic.cfg c.nic.dev c.cpu.external ∧
    (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device) ∧
    RunMac.Silent b c o ∧ Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  have r := after_read (q := q) step retired dma p.quiet (by simp [none]) (by rw [none]; exact p)
  rw [none,List.foldl_nil] at r
  exact r

theorem start_step (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (idle : b.nic.dev = q.phase.device) (address : regWord b.nic.cfg m Reg.mmioResp 8 = 0x1600000)
    (mark : q.Marker m) {v : UInt32} (issued : v.toNat = q.word)
    (one : o.mmioWrites = [⟨Reg.mmioRead,v⟩]) :
    q.Poll c.nic.cfg c.nic.dev c.cpu.external ∧ RunMac.Silent b c o ∧
    Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  have safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb := by
    rw [one]
    intro ev h
    obtain rfl := List.mem_singleton.mp h
    change Reg.mmioRead ≠ Reg.txSqDb ∧ Reg.mmioRead ≠ Reg.rxSqDb
    decide
  have r := after_read (q := q) step retired dma (idle.symm ▸ q.phase.quiet) safe (by
    rw [one,List.foldl_cons,List.foldl_nil]
    exact (q.handle_read (beginStep b.nic.cfg b.nic.dev m) dma idle address mark issued).1)
  exact ⟨r.1,r.2.2⟩

end Probe

end Kernel.Proofs.Direct.NicAdmin
