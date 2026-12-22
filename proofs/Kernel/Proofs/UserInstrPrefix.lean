import Kernel.Proofs.UserInstrReplay
import X86Proofs.Step.PrefixScan

namespace Kernel.Proofs.Direct.UserInstr.Prefix

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev PM := Runtime.PartialSpecM X86.Exception BusCpu
abbrev Error := Runtime.Error X86.Exception
abbrev Byte := BitVec 8
abbrev Raw := Instruction_Context × Byte × Int
abbrev Loop := Unit → ScanState → PM (ForInStep ScanState)

def Variant (i : Fin 16) (s z : BusCpu) : Prop :=
  ∃ st m es, AgreeOn (ReadSet i) m s.external.ram ∧ z = perturb s st m es

variable {i : Fin 16} {s z : BusCpu}

theorem Variant.self (i : Fin 16) (s : BusCpu) : Variant i s s :=
  ⟨s.external.status, s.external.ram, [], fun _ _ => rfl, by rw [perturb_nil]; rfl⟩

theorem Variant.rip (v : Variant i s z) : z.RIP = s.RIP := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

def Fault (err : Error) : Prop :=
  ∃ info : Exception_Info, err = .raised (.Exception_Info info) ∧
    (info.vector = GP_Exception ∨ info.vector = PF_Exception)

def Context (s : BusCpu) (c : Instruction_Context) : Prop :=
  ScanInv c ∧ c.mode = .IA32e_Mode ∧
    (c.segment = s.DS ∨ c.segment = s.FS ∨ c.segment = s.GS)

variable [Bindings]

def Seen (s : BusCpu) (ip : Addr) (x : Byte) : Prop :=
  ∃ n, ((Mem_Fetch ip 8).run (afterFetches s n)).1 = .ok x

def Finish (s : BusCpu) : Result Raw → Prop
  | .error e => Fault e
  | .ok (c,x,k) => Context s c ∧ 0 ≤ k ∧ k < 15 ∧
      Seen s (BitVec.add s.RIP (BitVec.ofInt 64 k)) x

def Scans (i : Fin 16) (s : BusCpu) (a : PM Raw) : Prop :=
  ∃ r n, Finish s r ∧ ∀ z, Variant i s z → a.run z = some (r, afterFetches z n)

inductive Iteration (s : BusCpu) (k : Nat) : Result (ForInStep ScanState) → Nat → Prop
  | fault {e : Error} {n : Nat} (h : Fault e) : Iteration s k (.error e) n
  | more {c : Instruction_Context} {b : Byte} (ctx : Context s c) (lt : k < 15) :
      Iteration s k (.ok (.yield (c,.ofValue b,((k+1 : Nat) : Int),true))) (k+1)
  | done {c : Instruction_Context} {b : Byte} (ctx : Context s c) (lt : k < 15)
      (seen : Seen s (BitVec.add s.RIP (BitVec.ofNat 64 k)) b) :
      Iteration s k (.ok (.done (c,.ofValue b,(k : Int),false))) (k+1)

def One (i : Fin 16) (s : BusCpu) (body : Loop) : Prop :=
  ∀ c b (k : Nat), Context s c → k ≤ 15 →
    ∃ r n, Iteration s k r n ∧ ∀ z, Variant i s z →
      (body () (c,b,(k : Int),true)).run (afterFetches z k) = some (r,afterFetches z n)

private theorem loopTail (body : Loop) (last : ScanState → PM Raw)
    (step : One i s body)
    (stop : ∀ z : BusCpu, ∀ c (b : Byte) (k : Nat),
      (last (c,.ofValue b,(k : Int),false)).run z = some (.ok (c,b,(k : Int)),z))
    (fuel k : Nat) (bound : k + fuel = 15) (c : Instruction_Context)
    (b : Runtime.InitializedBits 8) (ctx : Context s c) :
    ∃ r n, Finish s r ∧ ∀ z, Variant i s z →
      (Runtime.PartialLoop.forIn (c,b,(k : Int),true) body >>= last).run (afterFetches z k) =
        some (r, afterFetches z n) := by
  induction fuel generalizing k c b with
  | zero =>
    obtain ⟨r,n,h,run⟩ := step c b k ctx (by omega)
    cases h with
    | more _ lt => omega
    | done _ lt _ => omega
    | @fault e n fault =>
      refine ⟨.error e,n,fault,?_⟩
      intro z v
      apply partialSpecM_bind_run_error
      rw [Runtime.PartialLoop.forIn]
      exact partialSpecM_bind_run_error _ _ (run z v)
  | succ fuel ih =>
    obtain ⟨r,n,h,run⟩ := step c b k ctx (by omega)
    cases h with
    | @fault e n fault =>
      refine ⟨.error e,n,fault,?_⟩
      intro z v
      apply partialSpecM_bind_run_error
      rw [Runtime.PartialLoop.forIn]
      exact partialSpecM_bind_run_error _ _ (run z v)
    | @done d byte inv lt seen =>
      refine ⟨.ok (d,byte,(k : Int)),k+1,⟨inv,by omega,by omega,seen⟩,?_⟩
      intro z v
      exact (partialSpecM_bind_run _ _ (partialSpecM_loop_done_run _ _ _ (run z v))).trans
        (stop _ d byte k)
    | @more d byte inv _ =>
      obtain ⟨out,j,ok,rest⟩ := ih (k+1) (by omega) d (.ofValue byte) inv
      refine ⟨out,j,ok,?_⟩
      intro z v
      have next :
          (Runtime.PartialLoop.forIn (c,b,(k : Int),true) body).run (afterFetches z k) =
          (Runtime.PartialLoop.forIn (d,.ofValue byte,((k+1 : Nat) : Int),true) body).run
            (afterFetches z (k+1)) := by
        rw [Runtime.PartialLoop.forIn]
        exact partialSpecM_bind_run _ _ (run z v)
      have later := rest z v
      simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at next later ⊢
      rw [next]
      exact later

theorem loop (body : Loop) (last : ScanState → PM Raw) (c : Instruction_Context)
    (b : Runtime.InitializedBits 8) (ctx : Context s c)
    (step : One i s body)
    (stop : ∀ z : BusCpu, ∀ d (v : Byte) (k : Nat),
      (last (d,.ofValue v,(k : Int),false)).run z = some (.ok (d,v,(k : Int)),z)) :
    Scans i s (Runtime.PartialLoop.forIn (c,b,(0 : Int),true) body >>= last) := by
  obtain ⟨r,n,ok,run⟩ := loopTail body last step stop 15 0 rfl c b ctx
  refine ⟨r,n,ok,fun z v => ?_⟩
  have h := run z v
  rw [afterFetches_zero] at h
  exact h

theorem tooLong (s : BusCpu) :
    (Mem_Fetch (s.RIP + 15) 8).run s =
      (.error (.raised (.Exception_Info ⟨GP_Exception,0,0⟩)),s) := by
  have sub : BitVec.sub (s.RIP + 15) s.RIP = 15 := by
    exact (congrArg (fun x : Addr => BitVec.sub x s.RIP) (BitVec.add_comm s.RIP 15)).trans
      (BitVec.add_sub_cancel _ _)
  unfold Mem_Fetch
  rw [accelerated_eq_self]
  unfold Mem_Fetch.source
  simp only [assert_of_true, Int.reduceLE, decide_true, pure_bind,
    Int.reduceBEq, Bool.true_or]
  refine (specM_bind_run _ _ (show (get : Runtime.SpecM X86.Exception BusCpu BusCpu).run s =
      (.ok s,s) from rfl)).trans ?_
  refine (specM_bind_run _ _ (value := 1) rfl).trans ?_
  refine (specM_bind_run _ _
    (value := BitVec.add (BitVec.sub (s.RIP + 15) s.RIP) 1#64) rfl).trans ?_
  rw [sub]
  rfl

def Bytes (i : Fin 16) (s : BusCpu) : Prop :=
  ∀ (n : Nat) (ip : Addr), (BitVec.add (BitVec.sub ip s.RIP) 1#64).toNat ≤ 15 →
    ∃ r : Result Byte, (∀ err, r = .error err → Fault err) ∧
      ∀ z, Variant i s z →
        (Mem_Fetch ip 8).run (afterFetches z n) = (r,afterFetches z (n+1))

theorem Bytes.offset (h : Bytes i s) (k : Nat) (hk : k ≤ 15) :
    ∃ r n, (∀ err, r = .error err → Fault err) ∧
      (∀ b, r = .ok b → k < 15 ∧ n = k+1) ∧
      ∀ z, Variant i s z →
        (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 k)) 8).run (afterFetches z k) =
          (r,afterFetches z n) := by
  rcases Nat.lt_or_eq_of_le hk with lt | rfl
  · obtain ⟨r,ok,run⟩ := h k _ (fetch_offset_limit s.RIP k lt)
    exact ⟨r,k+1,ok,fun _ _ => ⟨lt,rfl⟩,run⟩
  · refine ⟨.error (.raised (.Exception_Info ⟨GP_Exception,0,0⟩)),15,?_,?_,?_⟩
    · intro err eq
      cases eq
      exact ⟨_,rfl,.inl rfl⟩
    · intro b eq
      contradiction
    · intro z v
      rw [← v.rip]
      exact tooLong (afterFetches z 15)

end Kernel.Proofs.Direct.UserInstr.Prefix
