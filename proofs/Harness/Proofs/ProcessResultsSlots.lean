import Harness.Proofs.ProcessResultsOutput
import Harness.Proofs.ProcessResultsDeny
import Harness.Proofs.ProcessResultsEmpty
import Harness.Proofs.ProcessResultsTruncate

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness Harness.Spec.Headline

variable {s t u : CPU} {xs bs : Bytes} {f : Frame} {result : Bool × Bytes}

theorem SameArgv.trans (h : SameArgv s t) (g : SameArgv t u) : SameArgv s u :=
  fun a mem => (g a mem).trans (h a mem)

theorem SameArgv.same (h : t.external = s.external) : SameArgv s t :=
  fun _ _ => by rw [h]

theorem SameArgv.ofChange {P : Nat → Prop} (d : Changed s.external t.external P)
    (away : ∀ i, 0x10000c0a0 ≤ i → i < 0x10000c0b8 → ¬ P i) : SameArgv s t := by
  intro a mem
  have span : 0x10000c0a0 ≤ (pcAt a).toNat ∧ (pcAt a).toNat + 8 ≤ 0x10000c0b8 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide
  exact d.load _ _ (by omega) (by intro i lo hi; exact away i (by omega) (by omega))

theorem SavedSlots.trans (h : SavedSlots s t) (g : SavedSlots t u) : SavedSlots s u :=
  ⟨g.sp.trans h.sp,fun off lo hi => (g.slots off lo hi).trans (h.slots off lo hi),
    h.template.trans g.template⟩

theorem SavedSlots.same (sp : stackPtr t = stackPtr s) (eq : t.external = s.external) :
    SavedSlots s t := ⟨sp,fun _ _ _ => by rw [sp,eq],.same eq⟩

theorem SavedSlots.ofChange {P : Nat → Prop} (room : StackRoom s) (sp : stackPtr t = stackPtr s)
    (delta : Changed s.external t.external P)
    (off : ∀ i, ((stackPtr s).toNat + 0x98 ≤ i ∧ i < (stackPtr s).toNat + 0x110) ∨
      (0x10000c0a0 ≤ i ∧ i < 0x10000c0b8) → ¬ P i) :
    SavedSlots s t := by
  refine ⟨sp,?_,.ofChange delta (fun i lo hi => off i (.inr ⟨lo,hi⟩))⟩
  intro i lo hi
  unfold StackRoom at room
  have addr : (stackPtr s + BitVec.ofNat 64 i).toNat = (stackPtr s).toNat+i :=
    bump_nat _ _ (by omega)
  rw [sp]
  exact delta.load _ _ (by omega) (by intro j a b; exact off j (.inl (by omega)))

theorem SavedSlots.put (room : StackRoom s) (sp : stackPtr t = stackPtr s)
    (delta : Changed s.external t.external (putFootprint s)) : SavedSlots s t := by
  have addr : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  refine .ofChange room sp delta ?_
  unfold putFootprint Spills SpanAt
  unfold StackRoom at room
  intros; omega

theorem SavedSlots.room (h : SavedSlots s t) (r : StackRoom s) : StackRoom t := by
  rw [StackRoom,h.sp]; exact r

theorem Output.earlier (h : Output t u result) (slots : SavedSlots s t) :
    Output s u result := ⟨slots.trans h.toSavedSlots,h.site,h.buf,h.success⟩

theorem Denied.output (h : Denied s t xs) (room : StackRoom s) (len : 0 < xs.length) :
    Output s t (false,xs) :=
  ⟨.put room h.sp h.frame,h.site,.fit h.buf len,by rw [dword,h.flag]; rfl⟩

theorem FileComplete.output (h : FileComplete s t xs) (room : StackRoom s) :
    Output s t (true,xs) :=
  ⟨.put room h.sp h.frame,h.site,.fit h.buf h.positive,by rw [dword,h.success]; rfl⟩

theorem ClosePath.route (h : ClosePath s t) : Route s t := by
  cases h with
  | data p => exact .ofLocal p
  | empty first call body last =>
    exact (Route.ofLocal first).join (.cons call ((Route.ofLocal body).append last))

theorem ChunkStored.route (h : ChunkStored s t xs bs) : Route s t := by
  obtain ⟨_,_,before,call,after⟩ := h.trace
  exact (Route.ofLocal before).join (.cons call (.ofLocal after))

theorem Marked.route (h : Marked s t u xs bs) : Route t u := by
  obtain ⟨_,_,_,_,first,call,body,close,last⟩ := h.path
  exact (Route.ofLocal first).join (.cons call (((Route.ofLocal body).append close).append last))

end JobChannel.HTTPS.Agent.ProcessResults
