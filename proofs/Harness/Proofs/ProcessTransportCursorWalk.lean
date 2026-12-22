import Harness.Proofs.ProcessTransportCursorFlags
import Harness.Proofs.ProcessTransportCursorSites

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)
open Http.Cpu

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root : X86.State σ} {i j : Nat}

structure CertStep (s t : X86.State σ) : Prop where
  next : stepTo s t
  ready : ReadyToStep s
  checked : ∃ op : Instruction σ, s.RIP = pcAt op.off ∧
    Slice ServiceElf.image op.off op.raw ∧ op.pre s ∧
    CodeIn (codeRange (pcAt op.off) op.raw) s ∧
    op.off < 0x4c6e ∧ SiteAt op.off op.raw.length s op.pre ∧ SafeEdge op.off t.RIP

theorem CertStep.certified (h : CertStep s t) :
    ∃ op : Instruction σ, s.RIP = pcAt op.off ∧
      Slice ServiceElf.image op.off op.raw ∧ op.pre s ∧ CodeIn (codeRange (pcAt op.off) op.raw) s ∧
      op.off < 0x4c6e ∧ SafeEdge op.off t.RIP := by
  obtain ⟨op,ip,pin,pre,code,lo,_,safe⟩ := h.checked
  exact ⟨op,ip,pin,pre,code,lo,safe⟩

theorem CertStep.ofStep (h : At s i) (op : Instruction σ) (pre : op.pre s)
    (pin : Slice ServiceElf.image op.off op.raw) (lo : i < 0x4c6e)
    (dest : SafeEdge i t.RIP) (st : stepTo s t)
    (off : op.off = i := by rfl)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) : CertStep s t :=
  ⟨st,h.ready,op,h.ip.trans (congrArg pcAt off.symm),pin,pre,
    ServiceElf.slice_code h.mapped pin,off.symm ▸ lo,off.symm ▸ site,off.symm ▸ dest⟩

theorem CertStep.noSend (step : CertStep s t) : t.RIP ≠ pcAt 0x1630 := by
  obtain ⟨_,_,_,_,_,_,_,edge⟩ := step.checked
  exact edge.2.1

inductive CertWalk : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : CertWalk s s
  | cons {s t u : X86.State σ} : CertStep s t → CertWalk t u → CertWalk s u

theorem CertWalk.one (h : CertStep s t) : CertWalk s t := .cons h (.nil _)

theorem CertWalk.join (h : CertWalk s t) (k : CertWalk t u) : CertWalk s u := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h (ih k)

theorem CertWalk.forget (h : CertWalk s t) : Binary.Walk s t := by
  induction h with
  | nil => exact ⟨0,.nil _⟩
  | cons h _ ih => exact (walk_one h.next).join ih

structure CertPath (root s : X86.State σ) (i : Nat) : Prop extends At s i where
  walk : CertWalk root s
  mem : s.external = root.external

theorem CertPath.start (h : At s i) : CertPath s s i := ⟨h,.nil _,rfl⟩

theorem CertPath.forget (h : CertPath root s i) : Http.Cpu.Path root s i :=
  ⟨h.toAt,h.walk.forget,h.mem⟩

theorem CertPath.join (h : CertPath root s i) (k : CertPath s t j) : CertPath root t j :=
  ⟨k.toAt,h.walk.join k.walk,k.mem.trans h.mem⟩

theorem CertPath.next (h : CertPath root s i) (step : CertStep s t) (ready : ReadyToStep t)
    (rip : t.RIP = pcAt j) (mem : t.external = s.external) : CertPath root t j :=
  ⟨(h.forget.next step.next ready rip mem).toAt,h.walk.join (.one step),mem.trans h.mem⟩

variable {op : Instruction σ}

theorem CertPath.editEffect (h : CertPath root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertPath root t next ∧ gpr t = setReg (gpr s) d v ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m,written ?_ ?_,e⟩
  · have w := e.writes; rw [put] at w; exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem CertPath.edit (h : CertPath root s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertPath root t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m,written ?_ ?_⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem CertPath.plain (h : CertPath root s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertPath root t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem CertPath.branch (h : CertPath root s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertPath root t (if cond s cc then yes else no) ∧ gpr t = gpr s := by
  obtain ⟨t,p,g,_⟩ := h.plain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put off lo
    (by split <;> assumption) site
  exact ⟨t,p,g⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
