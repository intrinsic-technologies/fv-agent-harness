import Kernel.Proofs.UserFaultFrame

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open UserFault
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private def Below (x y : Addr × Addr) := y.1.toNat + 8 ≤ x.1.toNat

private theorem descending (d : Payload) : d.words.Pairwise Below := by
  unfold Payload.words
  cases d.error <;> simp only [List.cons_append,List.nil_append,List.pairwise_cons,
    List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,List.Pairwise.nil,
    false_implies,forall_eq,forall_const,and_true,Below,Payload.pos]
  all_goals cases d.debug <;> decide

private theorem tail_frame (u : Uart.Bus) (p : Addr) (xs : List (Addr × Addr))
    (h : ∀ y ∈ xs, y.1.toNat + 8 ≤ p.toNat) :
    Frame (fun q => p.toNat ≤ q.toNat) u.ram
      (xs.foldl (fun b w => memStore b w.1 w.2) u).ram := by
  induction xs generalizing u with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [List.foldl_cons]
    refine Frame.trans ?_ (ih _ (fun w hw => h w (.tail _ hw)))
    apply bus_store_frame
    have lo := h y (.head _)
    exact ⟨by omega,fun _ hp => .inr (Nat.le_trans lo hp)⟩

private theorem saved_word (u : Uart.Bus) (xs : List (Addr × Addr))
    (order : xs.Pairwise Below) (w : Addr × Addr) (mem : w ∈ xs)
    (bound : w.1.toNat + 8 ≤ 2^64) :
    WordAt (xs.foldl (fun b x => memStore b x.1 x.2) u).ram w.1 w.2 := by
  induction xs generalizing u with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldl_cons]
    obtain ⟨le,h⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp mem with rfl | rest
    · apply (BusMemory.store_word u w.1 w.2).frame (tail_frame _ w.1 ys le)
      intro i hi
      rw [addr_sum _ _ (by omega)]
      omega
    · exact ih _ h rest

variable {m : Ram} {a v : Addr} {u : Uart.Bus} {d : Payload}

theorem read_saved (hf : Frame (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) (d.stores u).ram m)
    (mem : (a,v) ∈ d.words) : WordAt m a v := by
  have slots : Inside (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) a 8 := d.word_inside _ mem
  have hi : (a,v).1.toNat + 8 ≤ 2^64 := by
    change a.toNat + 8 ≤ 2^64
    exact Nat.le_trans slots.1 (by decide)
  exact (saved_word u d.words (descending d) _ mem hi).frame hf slots.byte

structure Saved (d : Payload) (m : Ram) : Prop where
  ss : WordAt m (d.pos 1) d.ss
  rsp : WordAt m (d.pos 2) d.rsp
  flags : WordAt m (d.pos 3) d.flags
  cs : WordAt m (d.pos 4) d.cs
  rip : WordAt m (d.pos 5) d.rip
  error : ∀ e, d.error = some e → WordAt m (d.pos 6) e

theorem saved (hf : Frame (TrapFrameBytes Kernel.Spec.Layout.c6iMetalLayout) (d.stores u).ram m) : Saved d m := by
  constructor
  · exact read_saved hf (by simp [Payload.words])
  · exact read_saved hf (by simp [Payload.words])
  · exact read_saved hf (by simp [Payload.words])
  · exact read_saved hf (by simp [Payload.words])
  · exact read_saved hf (by simp [Payload.words])
  · intro e he
    exact read_saved hf (by simp [Payload.words,he])

theorem Saved.selector (h : Saved d m) :
    memLoad m (d.pos 4) 8 = d.cs.extractLsb' 0 8 := by
  apply BusMemory.ValueAt.ram _ rfl
  intro i hi
  have zero : i = 0 := by omega
  subst i
  exact (h.cs 0 (by decide)).trans (congrArg some (storedByte_extractLsb' d.cs 0))

theorem Saved.user (h : Saved d m) (user : d.cs = 0x2b) (ordinary : d.debug = false) :
    memLoad m 0x123ffe0 8 = 0x2b := by
  have r := h.selector
  simp only [Payload.pos,ordinary,user] at r
  exact r

end Kernel.Proofs.Direct.SlotModel.TrapLanding
