import Harness.Proofs.ProcessTransportCursorApp

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)
open Http.Cpu (At)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {i j : Nat} {op : Instruction Slot.Mem}

theorem forget (path : ServiceWalk s t) : Binary.Walk s t := by
  induction path with
  | nil => exact ⟨0,.nil _⟩
  | cons step _ _ _ ih => exact (walk_one step.next).join ih

abbrev BeforeClose (pc : Word) : Prop := pc ≠ pcAt 0x1863 ∧ pc ≠ pcAt 0x18cb

abbrev QuietSite (pc : Word) : Prop :=
  pc ≠ pcAt 0x2a3 ∧ pc ≠ pcAt 0x1630 ∧
  pc ≠ pcAt _root_.Harness.Spec.Headline.ServiceSite.post ∧
  pc ≠ pcAt _root_.Harness.Spec.ServiceSlot.SecureForeign.mbedtls_ssl_write.pc ∧
  pc ≠ pcAt _root_.Harness.Spec.Headline.ServiceSite.writeResume ∧
  pc ≠ pcAt _root_.Harness.Spec.Headline.ServiceSite.readResume ∧ BeforeClose pc

theorem QuietSite.openAt {pc : Word} (h : QuietSite pc) : BeforeClose pc :=
  h.2.2.2.2.2.2

inductive CleanWalk : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : CleanWalk s s
  | cons {s u v : Slot.CPU} : ServiceStep s u → QuietSite u.RIP → CleanWalk u v → CleanWalk s v

theorem CleanWalk.one (step : ServiceStep s t) (site : QuietSite t.RIP) : CleanWalk s t :=
  .cons step site (.nil _)

theorem CleanWalk.join (a : CleanWalk s t) (b : CleanWalk t u) : CleanWalk s u := by
  induction a with
  | nil => exact b
  | cons step site _ ih => exact .cons step site (ih b)

theorem CleanWalk.service (a : CleanWalk s t) : ServiceWalk s t := by
  induction a with
  | nil => exact .nil _
  | cons step site _ ih => exact .cons step site.1 site.2.1 ih

abbrev OrdinaryTarget (pc : Word) : Prop :=
  (pc ≠ pcAt 0x49b8 ∧ pc ≠ pcAt 0x90) ∧ pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x18cc ∧ pc.toNat < 0x100004c6e

inductive Unchanged : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : Unchanged s s
  | cons {s u v : Slot.CPU} : ServiceStep s u → u.external = s.external →
      OrdinaryTarget u.RIP → Unchanged u v → Unchanged s v

theorem Unchanged.join (a : Unchanged s t) (b : Unchanged t u) : Unchanged s u := by
  induction a with
  | nil => exact b
  | cons edge mem dest _ ih => exact .cons edge mem dest (ih b)

structure Path (root s : Slot.CPU) (i : Nat) : Prop extends At s i where
  clean : CleanWalk root s
  mem : s.external = root.external
  unchanged : Unchanged root s

theorem Path.walk (p : Path root s i) : ServiceWalk root s := p.clean.service

theorem Path.start (h : At s i) : Path s s i := ⟨h,.nil _,rfl,.nil _⟩

theorem Path.join (h : Path root s i) (tail : Path s t j) : Path root t j :=
  ⟨tail.toAt,h.clean.join tail.clean,tail.mem.trans h.mem,h.unchanged.join tail.unchanged⟩

def Operand (i : Nat) (op : Instruction Slot.Mem) (s : Slot.CPU) : Prop :=
  op.pre s → (siteAccess i).Valid s i op.raw.length

macro "appsend_operand" : tactic => `(tactic| (
  intro hp
  first
  | exact True.intro
  | exact OperandBytes.read hp.2
  | exact OperandBytes.write hp.2
  | exact And.intro (OperandBytes.read hp.1.2) hp.2
  | exact OperandBytes.read hp.1.2
  | exact OperandBytes.write hp.1.2
  | exact OperandBytes.read hp.2.1
  | exact OperandBytes.write hp.2.1))

theorem cleanSingle (h : At s i) (op : Instruction Slot.Mem)
    (pre : op.pre s) (pin : Slice image op.off op.raw) (step : stepTo s t)
    (rip : t.RIP = pcAt j) (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (dest : SafeEdge i (pcAt j) := by decide)
    (valid : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt j) := by decide) : CleanWalk s t :=
  .one (.ofStep h op pre pin step off lo valid size pos (by rw [rip]; exact dest.2.2))
    (by rw [rip]; exact clean)

theorem Path.next (h : Path root s i) (edge : ServiceStep s t)
    (ready : ReadyToStep t) (rip : t.RIP = pcAt j) (mem : t.external = s.external)
    (clean : QuietSite (pcAt j) := by decide)
    (ordinary : OrdinaryTarget (pcAt j) := by decide) : Path root t j := by
  refine ⟨⟨?_,ready,h.wide,rip⟩,h.clean.join (.one edge (by rw [rip]; exact clean)),
    mem.trans h.mem,h.unchanged.join (.cons edge mem (by rw [rip]; exact ordinary) (.nil _))⟩
  intro n lt
  rw [mem]
  exact h.mapped n lt

theorem Path.editEffect (h : Path root s i)
    (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt next) := by decide)
    (ordinary : OrdinaryTarget (pcAt next) := by decide) :
    ∃ t, Path root t next ∧ gpr t = setReg (gpr s) d v ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have edge := ServiceStep.ofStep h.toAt op pre pin step off lo site size pos
    (by rw [e.rip,dst]; exact endOk.2.2)
  refine ⟨t,h.next edge r (e.rip.trans dst) m clean ordinary,written ?_ ?_,e⟩
  · have w := e.writes; rw [put] at w; exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

theorem Path.edit (h : Path root s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt next) := by decide)
    (ordinary : OrdinaryTarget (pcAt next) := by decide) :
    ∃ t, Path root t next ∧ gpr t = setReg (gpr s) d v := by
  obtain ⟨t,path,g,_⟩ := h.editEffect (op := op) next d v pin pre dst put off lo endOk site size pos clean ordinary
  exact ⟨t,path,g⟩

theorem Path.plain (h : Path root s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (endOk : SafeEdge i (pcAt next) := by decide)
    (site : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt next) := by decide)
    (ordinary : OrdinaryTarget (pcAt next) := by decide) :
    ∃ t, Path root t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have edge := ServiceStep.ofStep h.toAt op pre pin step off lo site size pos
    (by rw [e.rip,dst]; exact endOk.2.2)
  refine ⟨t,h.next edge r (e.rip.trans dst) m clean ordinary,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

theorem Path.branch (h : Path root s i) (yes no : Nat) (cc : BitVec 4)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = if cond s cc then pcAt yes else pcAt no)
    (put : (op.effect s).writes = [])
    (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (yesOk : SafeEdge i (pcAt yes) := by decide)
    (noOk : SafeEdge i (pcAt no) := by decide)
    (site : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (yesClean : QuietSite (pcAt yes) := by decide)
    (noClean : QuietSite (pcAt no) := by decide)
    (yesOrdinary : OrdinaryTarget (pcAt yes) := by decide)
    (noOrdinary : OrdinaryTarget (pcAt no) := by decide) :
    ∃ t, Path root t (if cond s cc then yes else no) ∧ gpr t = gpr s := by
  obtain ⟨t,p,g,_⟩ := h.plain (op := op) (if cond s cc then yes else no) pin pre
    (by rw [dst]; cases cond s cc <;> rfl) put off lo
    (by split <;> assumption) site size pos (by split <;> assumption) (by split <;> assumption)
  exact ⟨t,p,g⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
