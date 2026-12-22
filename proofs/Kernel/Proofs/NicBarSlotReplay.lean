import Kernel.Proofs.NicBarSlot
import Kernel.Proofs.NicBarLive
import Kernel.Proofs.SlotModelContext

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState}
  {pc next : Addr} {r : BitVec 5} {off : Nat} {src : BitVec 3} {s : BusCpu}

theorem Tables.kept (h : Tables a.cpu.external a.cpu.CR3) (g : SlotModel.Kept a c) :
    Tables c.cpu.external c.cpu.CR3 := by
  refine ⟨BootPT.slots_keep h.slots (g.tables.mono fun _ => SlotModel.Protected.devices),?_⟩
  rw [g.root]
  rcases h.path with ⟨eq,boot⟩ | ⟨i,eq,branch⟩
  · exact .inl ⟨eq,boot.keep (g.tables.mono fun _ => SlotModel.Protected.boot)⟩
  · exact .inr ⟨i,eq,SlotModel.Protected.mmio branch g.tables⟩

theorem SlotSite.replay [Bindings] (site : SlotSite pc next r off src) (cpu : Schedule.Input s)
    (maps : Tables s.external.ram s.CR3) (mem : Backed s.external.ram)
    (ip : s.RIP = pc) (base : (project s).reg r = ptr off)
    (hw : valid w) (other : Uart.Bus)
    (same : AgreeOutside (w.inPayload 3) other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) :
    ∃ t u, X86.Machine.step s = some (.next t) ∧
      X86.Machine.step {s with external := other} = some (.next u) ∧
      Replay (w.inPayload 3) t u other := by
  have frame : Frame Support s.external.ram other.ram :=
    fun p hp => same p (outside_payload hw 3 p hp)
  have tables : Frame BootPT.area s.external.ram other.ram :=
    frame.mono fun _ hp => .inr (.inl hp)
  obtain ⟨x,hx,bx,rx⟩ := site.raw cpu maps.mapping mem ip base
  obtain ⟨y,hy,by',ry⟩ := site.raw (SlotModel.CpuInput.alternate cpu other frame)
    (maps.frame tables).mapping (mem.key hw same) ip base
  have left := site.bus rx
  have right := site.bus ry
  rw [Source.alternate] at right
  rw [effect_alternate] at ry
  have ram : Frame (fun p => ¬ w.inPayload 3 p) s.external.ram other.ram := same
  refine ⟨x,y,hx,hy,⟨rx.full ry (bx.trans by'.symm),?_,?_⟩,?_,?_⟩
  · rw [left,right]
    exact out
  · rw [left,right]
    exact fun p hp => (ram.storeBoth (ptr off) ((Source.reg src).value (project s)) p hp).symm
  · rw [right]
    exact site.word.key hw _ _
  · rw [left,right]
    change _ ++ s.external.storesRev = _ ++ other.storesRev
    rw [log]

variable [Kernel.Proofs.NetworkConfig]

theorem SlotSite.issue (site : SlotSite pc next r off src) (h : SlotModel.Ready w e a)
    (clear : ¬ Resume.Pending a) (maps : Tables a.cpu.external a.cpu.CR3)
    (mem : Backed a.cpu.external) (ip : a.cpu.RIP = pc) (base : (view a).reg r = ptr off) :
    ∃ t, Issued w e a t next off (.reg src) := by
  letI : Bindings := bindAt e a
  have cpu := h.cpuInput clear
  obtain ⟨x,hx,_,rx⟩ := site.raw cpu maps.mapping mem ip base
  have step : BusStep e a x := hx
  refine ⟨x,step,rx,site.word,?_⟩
  constructor
  intro alt same
  have frame : AgreeOutside (w.inPayload 3) alt.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨v,u,hv,hu,rel⟩ :=
    site.replay cpu maps mem ip base h.world (input e alt).external frame rfl rfl
  have eq : v = x := StepResult.next.inj (Option.some.inj (hv.symm.trans hx))
  subst v
  have altStep : BusStep e alt u := by
    unfold BusStep
    rw [← same.2.2.1,← same.2.2.2.2.1]
    exact hu
  obtain ⟨obs,post⟩ := Service.paired_key h.world e same h.dma h.bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]
    exact altStep.retire
  · rw [step.stores,altStep.stores,rel.journal]
  · have keep : Frame (w.inPayload 3) alt.cpu.external u.external.ram := rel.untouched
    exact keep.trans (device_frame_on altStep.retire altStep.ram
      (cfg ▸ h.dma) (cfg ▸ h.bar) (key_disjoint h.world))

end Kernel.Proofs.Direct.NicBar
