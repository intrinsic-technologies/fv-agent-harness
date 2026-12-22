import Harness.Proofs.HighMainCertStablePath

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

variable {s t root : X86.State σ} {i j top : Nat}

variable {op : Instruction σ}

theorem StablePath.clockEdit (h : StablePath top root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) :
    ∃ t, StablePath top root t next ∧ gpr t = setReg (gpr s) d v ∧ stepTo s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m ordinary,written ?_ ?_,step⟩
  · have w := e.writes; rw [put] at w; exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem StablePath.clockPlain (h : StablePath top root s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) :
    ∃ t, StablePath top root t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t ∧ stepTo s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m ordinary,?_,e,step⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem StablePath.clockBranch (h : StablePath top root s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (yesTarget : ProtectedOffset yes := by decide)
    (noTarget : ProtectedOffset no := by decide) :
    ∃ t, StablePath top root t (if cond s cc then yes else no) ∧ gpr t = gpr s ∧ stepTo s t := by
  obtain ⟨t,p,g,_,step⟩ := h.clockPlain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put off lo
    (by split <;> assumption) site (by split <;> assumption)
  exact ⟨t,p,g,step⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
