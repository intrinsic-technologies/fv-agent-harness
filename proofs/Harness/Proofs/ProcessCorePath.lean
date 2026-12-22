import Harness.Proofs.ProcessCoreOperand

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller.Compiled
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary JobChannel.HTTPS.Agent
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {origin s t u : X86.State σ} {c : Region} {i j : Nat}

structure Executed (op : ToolsArgs.Instruction σ) (s t : X86.State σ) : Prop where
  atPC : s.RIP = pcAt op.off
  ready : ReadyToStep s
  code : CodeIn (codeRange (pcAt op.off) op.raw) s
  pre : op.pre s
  step : stepTo s t
  encoding : Encoding op.off op.raw
  access : Access op.off s
  target : op.raw = [0xc3] → (stackTop s).toNat < memoryLimit σ
  flags : Covers (outgoing op.off) (incoming t.RIP)

theorem Executed.effect {op : ToolsArgs.Instruction σ} (h : Executed op s t) :
    ReadyToStep t ∧ (op.effect s).Holds s t ∧
      t.external = (applyWrites s (op.effect s).writes).external := by
  obtain ⟨u,step,r,e⟩ := op.step s h.ready h.code h.pre
  have eq : u = t := CoreTransfer.deterministic step h.step
  subst t
  exact ⟨r,e,op.writes s h.ready h.code h.pre u h.step⟩

def Step (s t : X86.State σ) : Prop := ∃ op, Executed op s t

theorem Step.machine (h : Step s t) : stepTo s t := by
  obtain ⟨_,step⟩ := h
  exact step.step

inductive Route (c : Region) : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : Route c s s
  | cons {s t u : X86.State σ} : Member c s → Step s t → Route c t u → Route c s u

theorem Route.forget (p : Route c s t) : LocalPath c s t := by
  induction p with
  | nil => exact .nil _
  | cons m run _ ih => exact .cons m run.machine ih

theorem Route.join (p : Route c s t) (q : Route c t u) : Route c s u := by
  induction p with
  | nil => exact q
  | cons m run _ ih => exact .cons m run (ih q)

structure Cursor (c : Region) (origin s : X86.State σ) (i : Nat) : Prop extends Site c s i where
  encoded : Route c origin s
  mem : s.external = origin.external

theorem Cursor.route (h : Cursor c origin s i) : LocalPath c origin s := h.encoded.forget

theorem Cursor.forget (h : Cursor c origin s i) : Binary.Cursor c origin s i :=
  ⟨h.toSite,h.route,h.mem⟩

instance : Coe (Cursor c origin s i) (Binary.Cursor c origin s i) := ⟨Cursor.forget⟩

theorem start (h : Site c s i) : Cursor c s s i := ⟨h,.nil _,rfl⟩

instance : CoeTail (Binary.Cursor c s s i) (Cursor c s s i) := ⟨fun h => start h.toSite⟩

theorem Cursor.join (h : Cursor c origin s i) (k : Cursor c s t j) : Cursor c origin t j :=
  ⟨k.toSite,h.encoded.join k.encoded,k.mem.trans h.mem⟩

theorem exec {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Cursor c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (raw : Encoding i bs := by unfold JobChannel.Controller.Compiled.Encoding; kernel_rfl)
    (flow : Flows i j := by
      unfold JobChannel.Controller.Compiled.Flows JobChannel.Controller.Compiled.Covers
      first | split <;> kernel_rfl | kernel_rfl)
    (access : Access i s := by
      first
      | apply JobChannel.Controller.Compiled.Access.empty; rfl
      | apply JobChannel.Controller.Compiled.Access.read <;> first | assumption | rfl)
    (nonreturn : bs ≠ [0xc3] := by decide) :
    ∃ t, Cursor c origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have ip := e.rip.trans dest
  have runStep : Step s t := ⟨ToolsArgs.certifyAt i bs run exactly,h.rip,h.ready,code,ok,step,
    raw,access,fun eq => (nonreturn eq).elim,by rw [ip]; exact flow⟩
  exact ⟨t,⟨⟨r,ip,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.encoded.join (.cons (by rw [Member,h.rip]; exact range) runStep (.nil _)),eq.trans h.mem⟩,e⟩

end JobChannel.Controller.Compiled
