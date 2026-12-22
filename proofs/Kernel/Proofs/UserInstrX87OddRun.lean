import Kernel.Proofs.UserInstrX87OddReadable

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

def Run (op : Opcode i s esc c ip x n j keep) {α : Type} (m : Action α) : Prop :=
  ∀ (t : BusCpu) (e : MemEffect) (k : α → Action Unit), Stage op t e (m >>= k) → Good i s t e →
    (∀ v t' e', Good i s t' e' → t'.Next_IP = t.Next_IP → Stage op t' e' (k v) → PathReplay i s) →
    PathReplay i s

variable {op : Opcode i s esc c ip x n j keep} {α β γ : Type}

theorem Run.pure (v : α) : Run op (pure v : Action α) := fun _ _ _ st g cont =>
  cont v _ _ g rfl (Stage.step st v (fun _ => rfl))

theorem Run.bind {a : Action α} {f : α → Action β} (ha : Run op a) (hf : ∀ y, Run op (f y)) :
    Run op (a >>= f) := by
  intro t e k st g cont
  rw [bind_assoc] at st
  exact ha t e _ st g (fun v t' e' g' nx st' => hf v t' e' k st' g'
    (fun w t'' e'' g'' nx' st'' => cont w t'' e'' g'' (nx'.trans nx) st''))

theorem Run.ite (p : Prop) [Decidable p] {a b : Action α} (ha : p → Run op a)
    (hb : ¬p → Run op b) : Run op (if p then a else b) := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

theorem Run.uniform (d : DecoderState inst i s) {a : Action α} (u : Uniform a) : Run op a :=
  fun _ e _ st g cont => Stage.uniform d st g u (fun y t' g' nx st' => cont y t' e g' nx st')

theorem Run.read (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {N : Nat}
    {ty : Memory_Access_Type} (hs : UserAccess.SegmentOK seg off addr) (w : UserAccess.Width N)
    (valid : ty = .Memory_Read ∨ ty = .Memory_Read_Modify_Write) :
    Run op (Logical_Mem_Read seg off N ty .Normal_Alignment false) :=
  fun _ _ _ st g cont => Stage.read d st g hs w valid (fun v st' => cont v _ _ g.load rfl st')

theorem Run.write (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {N : Nat}
    {val : BitVec N} (hs : UserAccess.SegmentOK seg off addr) (w : UserAccess.Width N) :
    Run op (Logical_Mem_Write (size := N) seg off val .Normal_Alignment false false
      .Memory_Type_Unknown false) :=
  fun _ _ _ st g cont => Stage.write d st g hs w (fun _ g' st' => cont () _ _ g' rfl st')

theorem Run.writable (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {N : Nat}
    (hs : UserAccess.SegmentOK seg off addr) (w : UserAccess.Width N) :
    Run op (Check_Logical_Address_Is_Writable seg off N .Normal_Alignment) :=
  fun t e _ st g cont => Stage.writable d st g hs w
    (fun st' => cont () (afterFetches t 1) e ⟨g.safe,g.mx,g.confined⟩ rfl st')

theorem Run.readable (d : DecoderState inst i s) {seg : Segment} {off addr : Addr} {N : Nat}
    (hs : UserAccess.SegmentOK seg off addr) (w : UserAccess.Width N) :
    Run op (Check_Logical_Address_Is_Readable seg off N) :=
  fun t e _ st g cont => Stage.readable d st g hs w
    (fun st' => cont () (afterFetches t 1) e ⟨g.safe,g.mx,g.confined⟩ rfl st')

theorem Run.forIn (l : List γ) {f : γ → β → Action (ForInStep β)}
    (hf : ∀ a, a ∈ l → ∀ b, Run op (f a b)) : ∀ b, Run op (forIn l b f) := by
  induction l with
  | nil =>
    intro b
    rw [List.forIn_nil]
    exact Run.pure b
  | cons a as ih =>
    intro b
    rw [List.forIn_cons]
    refine Run.bind (hf a List.mem_cons_self b) ?_
    intro r
    cases r with
    | done b' => exact Run.pure b'
    | yield b' => exact ih (fun a' h => hf a' (List.mem_cons_of_mem _ h)) b'

theorem Run.finish {m : Action Unit} {t : BusCpu} {e : MemEffect} (d : DecoderState inst i s)
    (run : Run op m) (stage : Stage op t e m) (good : Good i s t e)
    (next : Canonical t.Next_IP) : PathReplay i s := by
  refine run t e (fun _ => Pure.pure ()) ?_ good ?_
  · intro z v
    rw [stage z v,bind_pure_unit]
  · intro _ t' e' g' nx st'
    exact Stage.finish d st' g' (Uniform.pure ()) (by rw [nx]; exact next)

end Kernel.Proofs.Direct.UserInstr.X87Odd
