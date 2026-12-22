import Harness.Proofs.Transport.ReceiveRoutineWrites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)
open Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root base s t u : Slot.CPU} {i j : Nat}

theorem Edges.one (pc : InBody s.RIP) (step : CertStep s t) (w : DirectWrite root s t) :
    Edges root s t := .cons pc step w (.nil _)

theorem Edges.join (h : Edges root s t) (k : Edges root t u) : Edges root s u := by
  induction h with
  | nil => exact k
  | cons pc e w _ ih => exact .cons pc e w (ih k)

theorem Edges.walk (h : Edges root s t) : CertWalk s t := by
  induction h with
  | nil => exact .nil _
  | cons _ e _ _ ih => exact .cons e ih

structure ReadPath (base s : Slot.CPU) (i : Nat) : Prop extends CertPath base s i where
  edges : ∀ root, Edges root base s

theorem ReadPath.start (h : At s i) : ReadPath s s i :=
  ⟨.start h, fun _ => .nil _⟩

theorem ReadPath.next (h : ReadPath base s i) (step : CertStep s t)
    (ready : ReadyToStep t) (rip : t.RIP = pcAt j) (mem : t.external = s.external)
    (inside : InBody (pcAt i) := by decide) :
    ReadPath base t j :=
  ⟨h.toCertPath.next step ready rip mem,
    fun root => (h.edges root).join (.one (by rw [h.ip]; exact inside) step (.still mem))⟩

variable {op : Instruction Slot.Mem}

theorem ReadPath.edit (h : ReadPath base s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (inside : InBody (pcAt i) := by decide) :
    ∃ t, ReadPath base t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m inside,written ?_ ?_⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem ReadPath.plain (h : ReadPath base s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (inside : InBody (pcAt i) := by decide) :
    ∃ t, ReadPath base t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m inside,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem ReadPath.branch (h : ReadPath base s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (inside : InBody (pcAt i) := by decide) :
    ∃ t, ReadPath base t (if cond s cc then yes else no) ∧ gpr t = gpr s := by
  obtain ⟨t,p,g,_⟩ := h.plain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put off lo
    (by split <;> assumption) site inside
  exact ⟨t,p,g⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
