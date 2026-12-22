import Harness.Proofs.ServiceHistoryWork
import Harness.Proofs.ServiceHistoryAdmissionSites
import Harness.Proofs.ServiceHistoryDeliverySites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}

structure Guarded (r : Routine) (c : Region) (s t : X86.State σ) (pc : Nat) : Prop
    extends Work r c s t pc where
  stop : memLoad t.external statePtr 32 = 4

theorem Guarded.move (h : Guarded r c s t pc) (p : Cursor c t u i)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) :
    Guarded r c s u i := ⟨h.toWork.move p sp bp,by rw [p.mem,h.stop]⟩

theorem Guarded.later (h : Guarded r c s t pc) (work : Work r c s u i)
    (d : Delta t.external u.external P) (f : Free P 0x100166694 0x100166698) :
    Guarded r c s u i := ⟨work,(d.load statePtr 32 (by decide) f).trans h.stop⟩

theorem Guarded.lib (h : Guarded r c s t pc) (p : CallResult c t u i (Below t n))
    (bound : n ≤ 200) : Guarded r c s u i := by
  have depth := h.room
  unfold Space at depth
  exact h.later (h.toWork.lib p bound) p.delta (by unfold Free Below; intros; omega)

theorem Guarded.store [Separate σ] (h : Guarded r c s t pc) {value : BitVec n}
    (w : PutBlock t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → LocalWrite r s l)
    (safe : 0x100166698 ≤ x.toNat) :
    Guarded r c s u j ∧ Delta t.external u.external (Span x (n/8)) ∧
      (n % 8 = 0 → n ≤ 128 → memLoad u.external x n = value) := by
  obtain ⟨work,d,eq⟩ := h.toWork.store w ok owner
  exact ⟨h.later work d (by unfold Free Span; intros; omega),d,eq⟩

namespace Admission

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem localSP (s : X86.State σ) :
    slotSP s Routine.send.slots = slotSP s 6 - 0x48 := by
  simp only [Routine.slots,slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

variable [StackModel σ]

theorem finish (h : Work .send code s t 0x287c) (ptr : gpr t 13 = Routine.send.pointer v.2)
    (len : gpr t 2 = word v.2.length) (rep : Rep t.external v.1)
    (out : Resident t.external providerPtr v.2) (sz : v.2.length ≤ 0x400000) :
    Returns .send s v := by
  obtain ⟨a,pa,ga⟩ := at287c h.toSite.start
  obtain ⟨b,pb,gb⟩ := at287f pa
  have sp : gpr b 4 = slotSP s 6 := by
    rw [gb,ga]
    change stackPtr t + 0x48 = _
    rw [h.sp,localSP,BitVec.sub_add_cancel]
  obtain ⟨u,back,mem⟩ := restore (h.exit pb sp (x := Routine.send.pointer v.2)
    (y := word v.2.length) (by rw [gb,ga]; exact ptr) (by rw [gb,ga]; exact len))
  exact h.result back mem rep out sz

theorem rejectBoth (h : Guarded .send code s t 0x287c)
    (ptr : gpr t 13 = 0) (len : gpr t 2 = 0) : Returns .send s (close state) :=
  finish h.toWork ptr len (stopped h.stop) (by intro _ hi; cases hi) (Nat.zero_le _)

theorem rejectPtr (h : Guarded .send code s t 0x287a)
    (ptr : gpr t 13 = 0) : Returns .send s (close state) := by
  obtain ⟨u,p,g⟩ := at287a h.toSite.start
  exact rejectBoth (h.move p (by rw [g]; rfl) (by rw [g]; rfl)) (by rw [g]; exact ptr)
    (by rw [g,BitVec.xor_self]; rfl)

theorem reject (h : Guarded .send code s t 0x2877) : Returns .send s (close state) := by
  obtain ⟨u,p,g⟩ := at2877 h.toSite.start
  exact rejectPtr (h.move p (by rw [g]; rfl) (by rw [g]; rfl))
    (by rw [g,BitVec.xor_self]; rfl)

end Admission

namespace Delivery

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem localSP (s : X86.State σ) :
    slotSP s Routine.receive.slots = slotSP s 6 - 0x38 := by
  simp only [Routine.slots,slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

variable [StackModel σ]

theorem finish (h : Work .receive code s t 0x2f23) (ptr : gpr t 0 = Routine.receive.pointer v.2)
    (len : gpr t 2 = word v.2.length) (rep : Rep t.external v.1)
    (out : Resident t.external batchPtr v.2) (sz : v.2.length ≤ 0x100000) :
    Returns .receive s v := by
  obtain ⟨b,pb,gb⟩ := at2f23 h.toSite.start
  have sp : gpr b 4 = slotSP s 6 := by
    rw [gb]
    change stackPtr t + 0x38 = _
    rw [h.sp,localSP,BitVec.sub_add_cancel]
  obtain ⟨u,back,mem⟩ := restore (h.exit pb sp (x := Routine.receive.pointer v.2)
    (y := word v.2.length) (by rw [gb]; exact ptr) (by rw [gb]; exact len))
  exact h.result back mem rep out sz

theorem rejectBoth (h : Guarded .receive code s t 0x2f23)
    (ptr : gpr t 0 = 0) (len : gpr t 2 = 0) : Returns .receive s (close state) :=
  finish h.toWork ptr len (stopped h.stop) (by intro _ hi; cases hi) (Nat.zero_le _)

end Delivery

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
