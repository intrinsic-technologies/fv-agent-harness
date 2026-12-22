import Kernel.Proofs.UserInstrX87OddD9Register
import Kernel.Proofs.UserInstrFloatArithmeticRecip
import X86Proofs.Step.Decode.Legacy0OpcodeD9

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

abbrev PAction := Runtime.PartialSpecM X86.Exception BusCpu

def Tot {α : Type} (P : PAction α) (M : Action α) : Prop := ∀ s, P.run s = some (M.run s)

def PUniform {α : Type} (P : PAction α) : Prop := ∃ M, Tot P M ∧ Uniform M

def PSets {α : Type} (ip : Addr) (P : PAction α) : Prop := ∃ M, Tot P M ∧ Sets ip M

variable {α β : Type} {a : PAction α} {A : Action α} {k : α → PAction β} {K : α → Action β}

theorem Tot.bind (ha : Tot a A) (hk : ∀ x, Tot (k x) (K x)) : Tot (a >>= k) (A >>= K) := by
  intro s
  rcases hA : A.run s with ⟨r,t⟩
  have hs : a.run s = some (r,t) := (ha s).trans (by rw [hA])
  cases r with
  | ok x =>
    rw [partialSpecM_bind_run _ _ hs,hk x t,specM_bind_run _ _ hA]
  | error e =>
    rw [partialSpecM_bind_run_error _ _ hs,specM_bind_run_error _ _ hA]

theorem Tot.ite (p : Prop) [Decidable p] {x y : PAction α} {X Y : Action α}
    (hx : Tot x X) (hy : Tot y Y) : Tot (if p then x else y) (if p then X else Y) := by
  by_cases h : p
  · simp only [h,↓reduceIte]
    exact hx
  · simp only [h,↓reduceIte]
    exact hy

theorem choose_congr {γ : Type} {p q : γ → Prop} (h : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    hp.choose = hq.choose := by
  subst h
  rfl

theorem PUniform.total (u : Uniform A) : PUniform (Runtime.liftTotal A) := ⟨A,fun _ => rfl,u⟩

theorem PUniform.pure (x : α) : PUniform (Pure.pure x : PAction α) :=
  ⟨Pure.pure x,fun _ => rfl,Uniform.pure x⟩

theorem PUniform.bind (ha : PUniform a) (hk : ∀ x, PUniform (k x)) : PUniform (a >>= k) := by
  obtain ⟨A,ta,ua⟩ := ha
  exact ⟨A >>= fun x => (hk x).choose,Tot.bind ta (fun x => (hk x).choose_spec.1),
    ua.bind (fun x => (hk x).choose_spec.2)⟩

theorem PUniform.ite (p : Prop) [Decidable p] {x y : PAction α}
    (hx : p → PUniform x) (hy : ¬p → PUniform y) : PUniform (if p then x else y) := by
  split
  · exact hx (by assumption)
  · exact hy (by assumption)

theorem PUniform.getThen (f : BusCpu → PAction α) (same : ∀ s z, f (overlay s z) = f s)
    (body : ∀ s, PUniform (f s)) : PUniform (get >>= f) := by
  refine ⟨get >>= fun s => (body s).choose,?_,?_⟩
  · intro s
    change (f s).run s = some (((body s).choose).run s)
    exact (body s).choose_spec.1 s
  · refine Uniform.getThen _ (fun s z => ?_) (fun s => (body s).choose_spec.2)
    exact choose_congr (congrArg (fun P => fun M => Tot P M ∧ Uniform M) (same s z)) _ _

theorem PUniform.lift {e : Except (Runtime.Error Empty) α} (h : ∃ v, e = .ok v) :
    PUniform (liftM e : PAction α) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨Pure.pure v,fun _ => rfl,Uniform.pure v⟩

theorem PUniform.readOf {m : Int} (v : Runtime.Bits m) (h : 0 ≤ m) :
    PUniform ((Runtime.InitializedBits.ofValue v).read : PAction (Runtime.Bits m)) :=
  ⟨Pure.pure v,fun _ => by
    change ((Runtime.InitializedBits.ofValue v).read : PAction _).run _ = _
    rw [read_ofValue v h]
    rfl,Uniform.pure v⟩

theorem PSets.thenPUniform {ip : Addr} (h : PSets ip a) (hk : ∀ x, PUniform (k x)) :
    PSets ip (a >>= k) := by
  obtain ⟨A,ta,sa⟩ := h
  exact ⟨A >>= fun x => (hk x).choose,Tot.bind ta (fun x => (hk x).choose_spec.1),
    sa.thenUniform (fun x => (hk x).choose_spec.2)⟩

theorem PUniform.thenPSets {ip : Addr} (h : PUniform a) (hk : ∀ x, PSets ip (k x)) :
    PSets ip (a >>= k) := by
  obtain ⟨A,ta,ua⟩ := h
  exact ⟨A >>= fun x => (hk x).choose,Tot.bind ta (fun x => (hk x).choose_spec.1),
    ua.thenSets (fun x => (hk x).choose_spec.2)⟩

theorem PSets.next (ip : Addr) :
    PSets ip (_root_.modify ({ · with Next_IP := ip }) : PAction Unit) :=
  ⟨_root_.modify ({ · with Next_IP := ip }),fun _ => rfl,Sets.next ip⟩

theorem PSets.guard {ip : Addr} (c : Instruction_Context) {m : PAction Unit} (h : PSets ip m) :
    PSets ip (do
      if c.lock_prefix_present then liftM Report_Invalid_Opcode
      if !(← Runtime.liftTotal FP87.Is_Enabled) then liftM Report_Not_Available_Exception
      m) := by
  obtain ⟨M,tm,sm⟩ := h
  refine ⟨_,?_,Sets.guard c sm⟩
  dsimp only
  repeat' first
    | exact tm
    | refine Tot.ite (c.lock_prefix_present = true) ?_ ?_
    | refine Tot.ite _ ?_ ?_
    | refine Tot.bind (fun _ => rfl) (fun _ => ?_)
    | dsimp only

variable [inst : Bindings]

theorem PSets.replay {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
    {ip : Addr} {x : BitVec 8} {n j : Nat} {m : PAction Unit} {target : Addr}
    (sets : PSets target m) (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (next : Canonical target) (k : Nat)
    (decode : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = m.run (afterFetches z k)) :
    PathReplay i s := by
  obtain ⟨M,tm,sm⟩ := sets
  exact Sets.replay sm op d next k (fun z v => (decode z v).trans (tm _))

def Exp2m1Total (inst : Bindings) : Prop :=
  ∀ x : F80_Type, ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_F2XM1.Binding.call (σ := Uart.Bus) x).run s) = some (.ok v)

theorem exp2m1Total {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : Exp2m1Total inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.1

theorem PUniform.exp2m1 (hb : Exp2m1Total inst) (x : BitVec 80) :
    PUniform (Emulate_F2XM1 x : PAction _) := by
  obtain ⟨v,hv⟩ := hb x
  refine ⟨Pure.pure v,fun st => ?_,Uniform.pure v⟩
  unfold Emulate_F2XM1
  change (Runtime.liftPartialNoSourceException
    (liftM (Emulate_F2XM1.Binding.call x st))).run st = _
  rw [show Emulate_F2XM1.Binding.call x st = ExceptT.mk (some (.ok v)) from hv st]
  rfl

end Kernel.Proofs.Direct.UserInstr.X87Odd
