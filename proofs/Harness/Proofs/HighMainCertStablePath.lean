import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessScrubStackWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)

variable [zone : SiteScope] {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

structure StablePath (top : Nat) (root s : X86.State σ) (i : Nat) : Prop
    extends ProtectedPath root s i where
  stable : StableWalk top root s

variable {s t root : X86.State σ} {i j top larger : Nat}

theorem StablePath.start (h : Http.Cpu.At s i) : StablePath top s s i :=
  ⟨ProtectedPath.start h, .nil _⟩

theorem StablePath.forget (h : StablePath top root s i) : Http.Cpu.Path root s i :=
  h.toProtectedPath.forget

theorem StablePath.join (h : StablePath top root s i) (k : StablePath top s t j) :
    StablePath top root t j :=
  ⟨h.toProtectedPath.join k.toProtectedPath,h.stable.join k.stable⟩

theorem StablePath.next (h : StablePath top root s i) (step : CertStep s t)
    (ready : ReadyToStep t) (rip : t.RIP = pcAt j) (mem : t.external = s.external)
    (ordinary : ProtectedOffset j := by decide) : StablePath top root t j :=
  ⟨h.toProtectedPath.next step ready rip mem ordinary,h.stable.join (.still step.next mem)⟩

variable {op : Instruction σ}

theorem StablePath.editEffect (h : StablePath top root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) :
    ∃ t, StablePath top root t next ∧ gpr t = setReg (gpr s) d v ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m ordinary,written ?_ ?_,e⟩
  · have w := e.writes; rw [put] at w; exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem StablePath.edit (h : StablePath top root s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) :
    ∃ t, StablePath top root t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,path,regs,_⟩ := h.editEffect (op := op) next d v pin pre dst put off lo endOk site ordinary
  exact ⟨t,path,regs⟩

theorem StablePath.plain (h : StablePath top root s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) :
    ∃ t, StablePath top root t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m ordinary,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem StablePath.branch (h : StablePath top root s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (yesTarget : ProtectedOffset yes := by decide)
    (noTarget : ProtectedOffset no := by decide) :
    ∃ t, StablePath top root t (if cond s cc then yes else no) ∧ gpr t = gpr s := by
  obtain ⟨t,p,g,_⟩ := h.plain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put off lo
    (by split <;> assumption) site (by split <;> assumption)
  exact ⟨t,p,g⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
