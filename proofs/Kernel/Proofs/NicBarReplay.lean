import Kernel.Proofs.NicBarRaw
import Kernel.Proofs.LiveCertificateReady

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {a : PlatformState}
  {pc next b : Addr} {r : BitVec 5} {off : Nat} {src : Source} {s t : BusCpu}

theorem Backed.key {m n : Ram} (h : Backed m) (hw : valid w)
    (same : AgreeOutside (w.inPayload 3) n m) : Backed n := by
  intro p lo hi
  have eq : peek n p = peek m p := same p (by rw [payload_iff hw]; omega)
  rw [eq]
  exact h p lo hi

theorem Word.key {p : Addr} (word : Word p) (hw : valid w) (m : Ram) (v : BitVec 32) :
    Frame (w.inPayload 3) m (memStore m p v) := by
  intro q hit
  rw [payload_iff hw] at hit
  apply memStore_getElem?_of_ne
  intro i hi eq
  have := word.hi
  have h := congrArg BitVec.toNat eq
  rw [addr_sum _ _ (by omega)] at h
  omega

theorem At.replay [Bindings] (site : At pc next r b off src) (cpu : CpuInput s)
    (root : s.CR3 = 0x1a00000) (boot : BootPT.Ready s.external.ram)
    (slots : UcWalk.Slots s.external.ram) (mem : Backed s.external.ram)
    (ip : s.RIP = pc) (base : (project s).reg r = b)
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
  obtain ⟨x,hx,bx,rx⟩ := site.raw cpu root boot slots mem ip base
  obtain ⟨y,hy,by',ry⟩ := site.raw (cpu.alternate other frame) root (boot.frame tables)
    (slots.frame tables) (mem.key hw same) ip base
  have left := site.bus rx
  have right := site.bus ry
  rw [src.alternate] at right
  rw [effect_alternate] at ry
  have ram : Frame (fun p => ¬ w.inPayload 3 p) s.external.ram other.ram := same
  refine ⟨x,y,hx,hy,⟨rx.full ry (bx.trans by'.symm),?_,?_⟩,?_,?_⟩
  · rw [left,right]
    exact out
  · rw [left,right]
    exact fun p hp => (ram.storeBoth (ptr off) (src.value (project s)) p hp).symm
  · rw [right]
    exact site.word.key hw _ _
  · rw [left,right]
    change _ ++ s.external.storesRev = _ ++ other.storesRev
    rw [log]

structure Issued (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (t : BusCpu)
    (next : Addr) (off : Nat) (src : Source) : Prop where
  step : BusStep e a t
  raw : Realizes (input e a) t (effect next off src (view a))
  word : Word (ptr off)
  privateStep : PrivateStep w e a (complete e a t).1 (complete e a t).2

variable [Kernel.Proofs.NetworkConfig]

theorem At.issue (site : At pc next r b off src) (h : Live.Ready w e a)
    (clear : ¬ Resume.Pending a) (root : a.cpu.CR3 = 0x1a00000)
    (boot : BootPT.Ready a.cpu.external) (slots : UcWalk.Slots a.cpu.external)
    (mem : Backed a.cpu.external) (ip : a.cpu.RIP = pc) (base : (view a).reg r = b) :
    ∃ t, Issued w e a t next off src := by
  letI : Bindings := bindAt e a
  have cpu := h.cpu.cpuInput clear
  obtain ⟨x,hx,_,rx⟩ := site.raw cpu root boot slots mem ip base
  have step : BusStep e a x := hx
  refine ⟨x,step,rx,site.word,?_⟩
  constructor
  intro alt same
  have frame : AgreeOutside (w.inPayload 3) alt.cpu.external a.cpu.external :=
    fun p hp => (same.2.2.2.2.2 p hp).symm
  obtain ⟨v,u,hv,hu,rel⟩ :=
    site.replay cpu root boot slots mem ip base h.cpu.world (input e alt).external frame rfl rfl
  have eq : v = x := StepResult.next.inj (Option.some.inj (hv.symm.trans hx))
  subst v
  have altStep : BusStep e alt u := by
    unfold BusStep
    rw [← same.2.2.1,← same.2.2.2.2.1]
    exact hu
  obtain ⟨obs,post⟩ := Service.paired_key h.cpu.world e same h.dma h.bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]
    exact altStep.retire
  · rw [step.stores,altStep.stores,rel.journal]
  · have keep : Frame (w.inPayload 3) alt.cpu.external u.external.ram := rel.untouched
    exact keep.trans (device_frame_on altStep.retire altStep.ram
      (cfg ▸ h.dma) (cfg ▸ h.bar) (key_disjoint h.cpu.world))

end Kernel.Proofs.Direct.NicBar
