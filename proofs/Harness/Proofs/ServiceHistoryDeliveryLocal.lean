import Harness.Proofs.ServiceHistoryDeliveryBridge

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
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
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes}

def Slot (i : Nat) := 7 ≤ i ∧ i ≤ 13
instance (i : Nat) : Decidable (Slot i) := inferInstanceAs (Decidable (7 ≤ i ∧ i ≤ 13))

def Cell (s : X86.State σ) (m : σ) (i : Nat) (x : Word) := memLoad m (slotSP s i) 64 = x
def commandPtr (s : X86.State σ) := slotSP s 7 + 4
def Count (s : X86.State σ) (m : σ) (k : Nat) :=
  memLoad m (commandPtr s) 32 = word32 k

theorem slotPos (h : Work .receive code s t pc) (i : Nat) (valid : Slot i := by decide) :
    (slotSP s i).toNat = (stackPtr s).toNat - i*8 :=
  (depth h).slot i (by unfold Slot at valid; omega)

theorem slotOK (h : Work .receive code s t pc) (i : Nat) (valid : Slot i := by decide) :
    LocalSlot .receive s (slotSP s i) 8 := by
  have pos := slotPos h i valid
  have sp := depth h
  unfold Space at sp
  unfold Slot at valid
  change (stackPtr s).toNat - 104 ≤ _ ∧ _
  omega

theorem commandPos (h : Work .receive code s t pc) :
    (commandPtr s).toNat = (stackPtr s).toNat - 52 := by
  have sp := depth h
  have pos := slotPos h 7
  unfold Space at sp
  have eq : (commandPtr s).toNat = (slotSP s 7).toNat + 4 := addr _ 4 (by omega)
  omega

theorem commandOK (h : Work .receive code s t pc) :
    LocalSlot .receive s (commandPtr s) 4 := by
  have sp := depth h
  have pos := commandPos h
  unfold Space at sp
  change (stackPtr s).toNat - 104 ≤ _ ∧ _
  omega

theorem slotRead (h : Work .receive code s t pc) (i : Nat) (valid : Slot i := by decide) :
    DataReadable t (slotSP s i) 8 := h.saved.live.read (.inl (h.slot (slotOK h i valid)))

theorem slotWrite (h : Work .receive code s t pc) (i : Nat) (valid : Slot i := by decide) :
    DataWritable t (slotSP s i) 8 := h.saved.live.write (h.slot (slotOK h i valid))

theorem addrCount (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffd4 = commandPtr s := by
  rw [h.bp]; simp only [commandPtr,slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem addr8 (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffc8 = slotSP s 8 := by
  rw [h.bp]; simp only [slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem addr9 (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffc0 = slotSP s 9 := by
  rw [h.bp]; simp only [slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem addr10 (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffb8 = slotSP s 10 := by
  rw [h.bp]; simp only [slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem addr11 (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffb0 = slotSP s 11 := by
  rw [h.bp]; simp only [slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem addr12 (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffa8 = slotSP s 12 := by
  rw [h.bp]; simp only [slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem addr13 (h : Work .receive code s t pc) :
    gpr t 5 + 0xffffffffffffffa0 = slotSP s 13 := by
  rw [h.bp]; simp only [slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem Cell.move (v : Cell s m i x) (d : Delta m m' P)
    (sp : Space s 2304) (free : Free P ((stackPtr s).toNat - i*8)
      ((stackPtr s).toNat - i*8 + 8)) (valid : Slot i := by decide) : Cell s m' i x := by
  have pos := sp.slot i (by unfold Slot at valid; omega)
  unfold Space at sp
  exact (d.load _ _ (by omega) (by rw [pos]; exact free)).trans v

theorem Count.move (v : Count s m k) (d : Delta m m' P)
    (sp : Space s 2304) (free : Free P ((stackPtr s).toNat - 52)
      ((stackPtr s).toNat - 52 + 4)) : Count s m' k := by
  have pos := sp.slot 7 (by decide)
  unfold Space at sp
  have eq : (commandPtr s).toNat = (slotSP s 7).toNat + 4 := addr _ 4 (by omega)
  have p : (commandPtr s).toNat = (stackPtr s).toNat - 52 := by omega
  exact (d.load _ _ (by omega) (by rw [p]; exact free)).trans v

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
