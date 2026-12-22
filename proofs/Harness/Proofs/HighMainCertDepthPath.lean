import Harness.Proofs.HighMainCertStablePath
import Harness.Proofs.ProcessScrubDepthWalk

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

structure DepthPath (top : Nat) (root s : X86.State σ) (i : Nat) : Prop
    extends StablePath top root s i where
  sp : stackPtr s = stackPtr root
  depth : DepthWalk (stackPtr root).toNat root s

variable {s t root : X86.State σ} {i j top larger : Nat}

theorem DepthPath.start (h : Http.Cpu.At s i) : DepthPath top s s i :=
  ⟨StablePath.start h, rfl, .nil _⟩

theorem DepthPath.forget (h : DepthPath top root s i) : Http.Cpu.Path root s i :=
  h.toStablePath.forget

theorem DepthPath.join (h : DepthPath top root s i) (k : DepthPath top s t j) :
    DepthPath top root t j :=
  ⟨h.toStablePath.join k.toStablePath,k.sp.trans h.sp,
    h.depth.join (k.depth.mono (Nat.le_of_eq (congrArg BitVec.toNat h.sp)))⟩

theorem DepthPath.next (h : DepthPath top root s i) (step : CertStep s t)
    (ready : ReadyToStep t) (rip : t.RIP = pcAt j) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s) (ordinary : ProtectedOffset j := by decide) :
    DepthPath top root t j :=
  ⟨h.toStablePath.next step ready rip mem ordinary,sp.trans h.sp,
    h.depth.join (.one step.next (Nat.le_of_eq (congrArg BitVec.toNat h.sp)))⟩

variable {op : Instruction σ}

theorem DepthPath.editEffect (h : DepthPath top root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) (ne : d ≠ 4 := by decide) :
    ∃ t, DepthPath top root t next ∧ gpr t = setReg (gpr s) d v ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have keep : ∀ k, k ≠ d → gpr t k = gpr s k := by
    intro k diff
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,diff]) rfl
  have sp : stackPtr t = stackPtr s := keep 4 (Ne.symm ne)
  refine ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m sp ordinary,
    written ?_ keep,e⟩
  have w := e.writes
  rw [put] at w
  exact w

theorem DepthPath.edit (h : DepthPath top root s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) (ne : d ≠ 4 := by decide) :
    ∃ t, DepthPath top root t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,path,regs,_⟩ := h.editEffect (op := op) next d v pin pre dst put off lo endOk site ordinary ne
  exact ⟨t,path,regs⟩

theorem DepthPath.plain (h : DepthPath top root s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (ordinary : ProtectedOffset next := by decide) :
    ∃ t, DepthPath top root t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have keep : gpr t = gpr s := funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl
  have sp : stackPtr t = stackPtr s := congrFun keep 4
  exact ⟨t,h.next (.ofStep h.toAt op pre pin lo
    (by rw [e.rip,dst]; exact endOk) step off site) r (e.rip.trans dst) m sp ordinary,keep,e⟩

theorem DepthPath.branch (h : DepthPath top root s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site)
    (yesTarget : ProtectedOffset yes := by decide)
    (noTarget : ProtectedOffset no := by decide) :
    ∃ t, DepthPath top root t (if cond s cc then yes else no) ∧ gpr t = gpr s := by
  obtain ⟨t,p,g,_⟩ := h.plain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put off lo
    (by split <;> assumption) site (by split <;> assumption)
  exact ⟨t,p,g⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
