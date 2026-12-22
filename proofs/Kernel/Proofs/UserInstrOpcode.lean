import Kernel.Proofs.UserInstrDispatch
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Escape

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {esc : Bool}
  {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

def decoder (esc : Bool) (ip : Addr) (c : Instruction_Context) : Prefix.PM Unit :=
  if esc then Decode_Legacy_1 ip c else Decode_Legacy_0 ip c

structure Opcode (i : Fin 16) (s : BusCpu) (esc : Bool) (c : Instruction_Context)
    (ip : Addr) (x : BitVec 8) (n j : Nat) (keep : Bool) : Prop where
  legacy : Prefix.Legacy s c
  clear : esc = true → keep = false
  origin : keep = true → ∃ b, Prefix.Seen s ip b ∧ scanPreservesRepeat b c = true
  run : Runs i s n (completeDecoded keep (decoder esc ip c))
  read : ∀ z, Prefix.Variant i s z →
    (Mem_Fetch ip 8).run (afterFetches z n) = (.ok x,afterFetches z j)

theorem features (env : Walk.PlatformControls inst) (z : BusCpu) : DecoderFeatures z :=
  ⟨env.features z _,env.features z _,env.features z _,env.features z _,
    env.features z _,env.features z _⟩

private theorem failed (esc : Bool) (h : c.rex2_prefix_present = false)
    {u : BusCpu} {e : Prefix.Error} (read : (Mem_Fetch ip 8).run s = (.error e,u)) :
    (decoder esc ip c).run s = some (.error e,u) := by
  cases esc
  · change (Decode_Legacy_0 ip c).run s = _
    unfold Decode_Legacy_0
    rw [ite_eq_right (fun a => Bool.false_ne_true (h.symm.trans a))]
    exact partialSpecM_bind_run_error _ _ (congrArg some read)
  · change (Decode_Legacy_1 ip c).run s = _
    unfold Decode_Legacy_1
    rw [ite_eq_right (fun a => Bool.false_ne_true (h.symm.trans a))]
    exact partialSpecM_bind_run_error _ _ (congrArg some read)

theorem selectOpcode (ready : FullReady s) (mem : Prefix.Bytes i s)
    (first : Dispatch i s) :
    FullReplay i s ∨ ∃ esc c ip x n j keep, Opcode i s esc c ip x n j keep := by
  have choose (esc : Bool) (c : Instruction_Context) (ip : Addr) (n : Nat) (keep : Bool)
      (legacy : Prefix.Legacy s c) (clear : esc = true → keep = false)
      (origin : keep = true → ∃ b, Prefix.Seen s ip b ∧ scanPreservesRepeat b c = true)
      (run : Runs i s n (completeDecoded keep (decoder esc ip c))) :
      FullReplay i s ∨ ∃ esc c ip x n j keep, Opcode i s esc c ip x n j keep := by
    obtain ⟨r,j,f,read⟩ := mem.fetch (n := n) ip
    cases r with
    | ok x => exact .inr ⟨esc,c,ip,x,n,j,keep,legacy,clear,origin,run,read⟩
    | error e =>
      obtain ⟨info,rfl,vector⟩ := f e rfl
      refine .inl (.fault ready j info (vector.imp_right Or.inl) ?_)
      intro z v
      exact (run z v).trans
        (completeDecoded_run_error _ _ (failed esc legacy.1.1.2.1 (read z v)))
  cases first with
  | replay done => exact .inl done
  | primary c ip op n legacy seen run =>
    refine choose false c ip n (scanPreservesRepeat op c) legacy (fun bad => by contradiction) ?_ run
    intro keeps
    refine ⟨op,seen ?_,keeps⟩
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst op
    rw [scanPreservesRepeat_escape] at keeps
    contradiction
  | escape c ip n legacy run =>
    exact choose true c ip n false legacy (fun _ => rfl) (fun bad => by contradiction) run

theorem Opcode.ok (op : Opcode i s esc c ip x n j keep)
    (v : Prefix.Variant i s z) {t : BusCpu}
    (done : (decoder esc ip c).run (afterFetches z n) = some (.ok (),t)) :
    Fetch_And_Execute.run z = some (.ok (),finishDecoded keep t) :=
  (op.run z v).trans (completeDecoded_run_ok _ _ done)

theorem Opcode.error (op : Opcode i s esc c ip x n j keep)
    (v : Prefix.Variant i s z) {t : BusCpu} {e : Prefix.Error}
    (done : (decoder esc ip c).run (afterFetches z n) = some (.error e,t)) :
    Fetch_And_Execute.run z = some (.error e,t) :=
  (op.run z v).trans (completeDecoded_run_error _ _ done)

theorem Opcode.ud (op : Opcode i s esc c ip x n j keep) (h : FullReady s)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error Prefix.ud,afterFetches z j)) :
    FullReplay i s :=
  .fault h j ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fun z v => op.error v (run z v)

end Kernel.Proofs.Direct.UserInstr
