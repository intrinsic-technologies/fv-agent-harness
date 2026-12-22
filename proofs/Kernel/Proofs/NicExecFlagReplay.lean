import Kernel.Proofs.NicExecFlagRaw
import Kernel.Proofs.Readback
import Kernel.Proofs.LiveCertificateStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {s t u : BusCpu} {o : StepObs} {v : BitVec 32} {pc : Addr} {x : View}
  {P : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem flagKeep (m : Ram) (v : BitVec 32) :
    Frame (fun p => ¬ Window 0x62a9d8 4 p) m (memStore m 0x62a9d8 v) :=
  Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp ⟨lo,hi⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem flagSupport {p : Addr} (hp : Window 0x62a9d8 4 p) : Support p := by
  have inside : Inside Inputs 0x62a9d8 4 := by direct_guard []
  exact .inr (.inr (inside.2.2 p hp.1 hp.2))

omit [Kernel.Proofs.NetworkConfig] in
theorem flagLog (v : BitVec 32) (m : Uart.Bus) :
    ((Write.store 0x62a9d8 v).bus m).storesRev =
      (Write.store 0x62a9d8 v).journal.reverse ++ m.storesRev ∧
    ((Write.store 0x62a9d8 v).bus m).writesRev = m.writesRev :=
  BusMemory.exact_log m 0x62a9d8 v (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem flagReplay {other : Uart.Bus} (h : Realizes s t (flagEffect v x))
    (j : Realizes {s with external := other} u (flagEffect v x))
    (r : residue t = residue u) (sep : ∀ p, Support p → ¬ P p)
    (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Replay P t u other := by
  have ht : t.external = (Write.store 0x62a9d8 v).bus s.external := h.bus
  have hu : u.external = (Write.store 0x62a9d8 v).bus other := j.bus
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨⟨h.full j r,?_,?_⟩,?_,?_⟩
  · rw [ht,hu,(flagLog v _).2,(flagLog v _).2,out]
  · rw [ht,hu,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := .store 0x62a9d8 v) mem p hp).symm
  · rw [hu,Write.projection]
    exact fun p hp => flagKeep _ v p fun hit => sep p (flagSupport hit) hp
  · rw [ht,hu,(flagLog v _).1,(flagLog v _).1,log]

structure FlagIssue (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (v : BitVec 32) : Prop where
  uniform : InterruptReplay.Uniform e b t
  raw : Realizes (input e b) t (flagEffect v (view b))

theorem FlagSite.issue (site : FlagSite pc v) (ready : Live.Ready w e b)
    (clear : ¬ Resume.Pending b) (ip : b.cpu.RIP = pc) : ∃ t, FlagIssue e b t v := by
  letI : Bindings := bindAt e b
  have cpu := ready.cpu.cpuInput clear
  obtain ⟨t,step,book,raw⟩ := site.raw cpu ip
  refine ⟨t,⟨step,?_⟩,raw⟩
  intro m status P sep same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have apart : ∀ p, Support p → ¬ P p := fun p hp => sep p (.inl hp)
  have fr : Frame Support b.cpu.external m := fun p hp => same p (apart p hp)
  obtain ⟨u,step',book',raw'⟩ := site.raw (cpu.alternate other fr) ip
  exact ⟨u,step',flagReplay (other := other) raw raw' (book.trans book'.symm)
    apart same rfl rfl⟩

namespace FlagIssue
variable (issue : FlagIssue e b t v)
include issue

omit [Kernel.Proofs.NetworkConfig] in
theorem ram : t.external.ram = memStore b.cpu.external 0x62a9d8 v := by
  rw [issue.raw.bus,Write.projection]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem journal : storesAt e b = (Write.store 0x62a9d8 v).journal := by
  rw [issue.uniform.1.stores,issue.raw.bus]
  change ((Write.store 0x62a9d8 v).bus (input e b).external).storesRev.reverse = _
  rw [(flagLog v _).1]
  change ((Write.store 0x62a9d8 v).journal.reverse ++ []).reverse = _
  rw [List.append_nil,List.reverse_reverse]

omit [Kernel.Proofs.NetworkConfig] in
theorem frame : Frame (fun p => ¬ Window 0x62a9d8 4 p) b.cpu.external t.external.ram := by
  rw [issue.ram]
  exact flagKeep _ _

theorem service (h : Live.Ready w e b) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.cpu.core.priv
  refine Nmi.liveService h.cpu.world h.precise h.dma h.bar issue.uniform h.cpu.core.cs priv
    (issue.frame.mono fun _ nic hit => flagAway h.cpu.world hit nic) ?_ issue.raw.port
  rw [issue.raw.bus]
  exact (flagLog v _).2

omit [Kernel.Proofs.NetworkConfig] in
theorem result (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Matches ((flagEffect v (view b)).apply (view b)) (view c) := by
  refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issue.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issue.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issue.raw.flags,?_⟩
  change Frame Inputs (memStore b.cpu.external 0x62a9d8 v) c.cpu.external
  rw [← issue.ram]
  exact svc.frame.mono fun _ hp => (Inputs.stable hw hp).2

end FlagIssue
end Kernel.Proofs.Direct.NicExec
