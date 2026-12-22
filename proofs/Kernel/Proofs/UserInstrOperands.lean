import Kernel.Proofs.UserInstrLive
import X86Proofs.Step.Address

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {n : Nat} {α β : Type}
  {c : Instruction_Context} {ip : Addr}

theorem DecoderState.fetch [inst : Bindings] (d : DecoderState inst i s)
    (ip : Addr) (size : Nat) (width : size = 8 ∨ size = 16 ∨ size = 32 ∨ size = 64) :
    Prefix.Reads i s n (Mem_Fetch ip size) := by
  obtain ⟨r,count,f,_,_,_,run⟩ :=
    UserAccess.fetch d.hardware d.code d.memory.holes (d.memory.slots i) n ip size width
  exact ⟨r,n+count,f,run⟩

namespace Prefix

theorem Legacy.address (h : Legacy s c) : c.address_size = 32 ∨ c.address_size = 64 := by
  rw [h.2.2,scanAddressSize]
  split <;> simp

theorem Variant.gpr (v : Variant i s z) (j : Nat) : (afterFetches z j).GPR = s.GPR := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Reads.reg (m : Mode s) (r : BitVec 5) (N : Int) (lo : 0 ≤ N) (hi : N ≤ 64) :
    Reads i s n (Read_GPR r N) := by
  refine ⟨.ok (s.GPR[gprIndex r].setWidth N.toNat),n,(fun _ eq => by cases eq),?_⟩
  intro z v
  rw [readGPR_run _ _ _ lo hi (m.after v n),v.gpr]

def OperandRead (i : Fin 16) (s : BusCpu) (n : Nat) (a : SM α) (P : α → Prop) : Prop :=
  ∃ r j, (∀ err, r = .error err → Fault err) ∧ (∀ x, r = .ok x → P x) ∧
    ∀ z, Variant i s z → a.run (afterFetches z n) = (r,afterFetches z j)

namespace OperandRead
variable {P : α → Prop} {Q : β → Prop}

theorem done (a : SM α) (x : α) (post : P x)
    (run : ∀ z, Variant i s z → a.run (afterFetches z n) = (.ok x,afterFetches z n)) :
    OperandRead i s n a P := by
  refine ⟨.ok x,n,(fun _ eq => by cases eq),?_,run⟩
  intro y eq
  cases eq
  exact post

theorem ret (x : α) (post : P x) : OperandRead i s n (pure x) P :=
  done _ x post (fun _ _ => rfl)

theorem bind (a : SM α) (k : α → SM β) (h : OperandRead i s n a P)
    (rest : ∀ x j, P x → OperandRead i s j (k x) Q) :
    OperandRead i s n (a >>= k) Q := by
  obtain ⟨r,j,f,post,run⟩ := h
  cases r with
  | error e =>
    refine ⟨.error e,j,?_,(fun _ eq => by cases eq),fun z v => specM_bind_run_error _ _ (run z v)⟩
    intro err eq
    cases eq
    exact f e rfl
  | ok x =>
    obtain ⟨out,l,g,ok,later⟩ := rest x j (post x rfl)
    exact ⟨out,l,g,ok,fun z v => (specM_bind_run _ _ (run z v)).trans (later z v)⟩

theorem read (a : SM α) (k : α → SM β) (h : Reads i s n a)
    (rest : ∀ x j, OperandRead i s j (k x) Q) :
    OperandRead i s n (a >>= k) Q := by
  obtain ⟨r,j,f,run⟩ := h
  exact bind _ _ (P := fun _ => True) ⟨r,j,f,fun _ _ => trivial,run⟩ (fun x l _ => rest x l)

theorem step (a : SM α) (k : α → SM β) (x : α)
    (run : ∀ z : BusCpu, a.run z = (.ok x,z))
    (next : OperandRead i s n (k x) Q) : OperandRead i s n (a >>= k) Q := by
  obtain ⟨r,j,f,post,rest⟩ := next
  exact ⟨r,j,f,post,fun z v => (specM_bind_run _ _ (run _)).trans (rest z v)⟩

theorem add (ip : Addr) (off : Int) (k : Addr → SM β)
    (next : OperandRead i s n (k (BitVec.add ip (BitVec.ofInt 64 off))) Q) :
    OperandRead i s n (liftM (Std.Bits.Add_int (n := 64) ip off) >>= k) Q :=
  step _ _ _ (fun _ => rfl) next

theorem extend (size : Int) (x : Runtime.Bits size) (k : Addr → SM β)
    (width : size = 8 ∨ size = 32 ∨ size = 64)
    (next : ∀ y, OperandRead i s n (k y) Q) :
    OperandRead i s n (Std.Bits.Sign_Extend (source_size := size) x 64 >>= k) Q := by
  rcases width with rfl | rfl | rfl <;>
    exact step _ _ (BitVec.signExtend 64 x) (fun _ => rfl) (next _)

theorem multiply (x : Addr) (scale : Int) (k : Addr → SM β)
    (next : OperandRead i s n (k (x * BitVec.ofInt 64 scale)) Q) :
    OperandRead i s n (liftM (Std.Bits.Multiply_int (n := 64) x scale) >>= k) Q :=
  step _ _ _ (fun _ => rfl) next

theorem branch (p : Prop) [Decidable p] (a b : SM α)
    (yes : OperandRead i s n a P) (no : OperandRead i s n b P) :
    OperandRead i s n (if p then a else b) P := by
  split <;> assumption

end OperandRead

def Resolved (s : BusCpu) (c : Instruction_Context) (seg : Segment) : Prop :=
  seg = effSegment c s.DS ∨ seg = effSegment c s.SS

def Advanced (ip next : Addr) : Prop := ∃ k : Nat, k ≤ 5 ∧ next = ip + BitVec.ofNat 64 k

theorem resolved (mode : c.is_mode64 = true) (p : Prop) [Decidable p] :
    OperandRead i s n (if p then (do Get_Effective_Segment c (← get).SS)
      else (do Get_Effective_Segment c (← get).DS)) (Resolved s c) := by
  split
  · refine .done _ (effSegment c s.SS) (.inr rfl) ?_
    intro z v
    refine (specM_bind_run _ _ (get_run (afterFetches z n))).trans ?_
    rw [getEffectiveSegment_run_eff _ _ mode]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine .done _ (effSegment c s.DS) (.inl rfl) ?_
    intro z v
    refine (specM_bind_run _ _ (get_run (afterFetches z n))).trans ?_
    rw [getEffectiveSegment_run_eff _ _ mode]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Prefix
end Kernel.Proofs.Direct.UserInstr
