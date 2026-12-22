import Kernel.Proofs.NicAdminSubmitSignal
import Kernel.Proofs.FlowCertHostWait

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions FlowCert Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c x y : PlatformState} {i k : Nat} {o : StepObs}
  {cfg : Ena.Config} {m : Ram}

def waitingHost : Ena.Device := armAdmin { resetFinished := true } 1

theorem waitingHost.quiet : NoTraffic waitingHost :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem waitingHost.early : Early waitingHost :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun h _ => absurd h (by decide)⟩

theorem handleFrame {P : Addr → Prop} (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32)
    (keep : Frame P s.ram (setReg s Reg.aqDb sentinel.toNat).ram) :
    Frame P s.ram (handle s ⟨Reg.aqDb,v⟩).ram := by
  let a := setReg s Reg.aqDb sentinel.toNat
  have cases : handle s ⟨Reg.aqDb,v⟩ = a ∨
      handle s ⟨Reg.aqDb,v⟩ = withCtrl a {a.nic.ctrl with adminTail := some v.toNat} := by
    simp only [handle,show (Reg.aqDb == Reg.devCtl) = false by decide,
      show (Reg.aqDb == Reg.mmioRead) = false by decide,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl
  rcases cases with eq | eq <;> rw [eq] <;> exact keep

theorem adminConfig (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) :
    Frame NicBar.ConfigBytes s.ram (handle s ⟨Reg.aqDb,v⟩).ram :=
  handleFrame s v ((NicBar.control_write s sentinel.toNat (off := Reg.aqDb)
    (by unfold NicBar.OtherWord; decide)).mono fun _ hp => .inl hp)

theorem adminInputs (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) :
    Frame AdminInput s.ram (handle s ⟨Reg.aqDb,v⟩).ram := by
  apply handleFrame s v
  rw [(Service.Shadow.write s (off := Reg.aqDb) (by decide) sentinel.toNat).2,Service.bar_base]
  change Frame AdminInput _ (put _ (0xa8000000 + 0x2c) 4 _)
  apply Frame.block _ _ _ _ (by omega)
  intro p hp
  unfold AdminInput Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem hostDoor (s : Kernel.Proofs.Checked.Ena.Step cfg m) (input : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (start : s.nic = { resetFinished := true })
    (regs : NicBar.AdminRegs cfg s.ram) (events : NicBar.AenqRegs cfg s.ram)
    (bytes : AqBytes s.ram 0 (wire 0 hostBytes)) (host : HostData s.ram)
    (back : HostBacked s.ram) :
    (serviceControl (handle s ⟨Reg.aqDb,1⟩) input).nic = afterHost waitingHost input := by
  let a := handle s ⟨Reg.aqDb,1⟩
  obtain ⟨state,ar⟩ := adminHandle s 1 (by rw [start]) (by rw [start]) regs (by rw [start])
  have armed : a.nic = waitingHost := by rw [show a.nic = _ from state,start]; rfl
  have inputs : Frame AdminInput s.ram a.ram := adminInputs s 1
  have area : Frame (Window 0x1608000 196) s.ram a.ram :=
    inputs.mono fun _ hp => .inr (.inr hp)
  have ctrl := hostControl (s := a) input dma ar (events.keep (adminConfig s 1))
    (armed.symm ▸ waitingHost.early) (by rw [armed]; rfl) (by rw [armed]; rfl)
    (by rw [armed]; rfl) (by rw [armed]; rfl)
    (bytes.frame (by decide) (inputs.mono fun _ hp => .inl hp))
    (host.frame area) (back.frame area)
  exact ctrl.trans (congrArg (fun d => afterHost d input) armed)

theorem Fired.host (f : Fired w e sig 0 hostBytes i b k x y o)
    (start : b.nic.dev = { resetFinished := true })
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external)
    (host : HostData b.cpu.external) :
    y.nic.dev = afterHost waitingHost (e.nicInput x.stepNum) ∧
    RunMac.Silent x y o ∧ Service.Shadow.Rearmed y.nic.cfg y.nic.dev y.cpu.external := by
  have reset : x.nic.dev = { resetFinished := true } :=
    (f.early (start.symm ▸ AdminIdle.reset)).1.trans start
  obtain ⟨ar,ev⟩ := f.registers regs events
  have input := f.issued.before
  have ctrl := hostDoor (beginStep x.nic.cfg x.nic.dev (sentRam x 0))
    (e.nicInput x.stepNum) input.dma reset ar ev f.wireBytes
    (host.frame (f.inputs.mono fun _ hp => .inr (.inr hp)))
    (input.dmaBacked.host.frame ((sentRam.inputs x 0).mono fun _ hp => .inr (.inr hp)))
  have safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb := by
    rw [f.event]
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    decide
  have post := after_control f.issued.edge f.retired safe
  dsimp only at post
  rw [(raised_fields (sig k) x).1,(raised_fields (sig k) x).2.2.1,
    f.event,List.foldl_cons,List.foldl_nil] at post
  have quiet := afterHost_quiet waitingHost.quiet (e.nicInput x.stepNum)
  obtain ⟨dev,_,silent,armed⟩ := post (ctrl.symm ▸ quiet)
  exact ⟨dev.trans ctrl,silent_raise _ (silent (by rw [reset]; exact ⟨rfl,rfl⟩)),armed⟩

theorem Fired.attributes (f : Fired w e sig 1 attributeBytesArray i b k x y o)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (mac : b.nic.cfg.mac = w.deviceMac) (idle : AdminIdle b.nic.dev)
    (run : b.nic.dev.resetting = false) (req : AwaitAttributes (armAdmin b.nic.dev 2)) :
    let input := e.nicInput x.stepNum
    y.nic.dev = afterAttributes (armAdmin b.nic.dev 2) input ∧
    RunMac.Silent x y o ∧ Service.Shadow.Rearmed y.nic.cfg y.nic.dev y.cpu.external ∧
    (input.adminReady = true → y.nic.dev.ctrl.failed = false → ReportedMac w y) := by
  have nic := (raised_fields (sig k) x).1
  have pre : (raiseSignal (sig k) x).nic.dev = b.nic.dev := by rw [nic,(f.early idle).1]
  have ar : NicBar.AdminRegs x.nic.cfg (sentRam x 1) := by
    rw [f.cfg]
    exact (regs.frame f.bar).keep (sentRam.config x 1)
  have hit := adminSignal (w := w) f.issued.edge f.retired f.event
    (by rw [nic]; exact f.issued.before.dma) (by rw [nic,f.cfg,mac])
    (by rw [nic]; exact ar) f.wireBytes (by rw [pre,run]) (by rw [pre,idle.free])
    (by rw [pre]; exact req)
  dsimp only at hit ⊢
  rw [pre,(raised_fields (sig k) x).2.2.1] at hit
  exact ⟨hit.1,silent_raise _ hit.2.1,hit.2.2⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
