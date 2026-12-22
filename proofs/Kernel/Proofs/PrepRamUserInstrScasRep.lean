import Kernel.Proofs.PrepRamUserInstrScasLoop

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.maxSteps 450

def PartialIteration (i : Fin 16) (s : BusCpu) (act : Prefix.PM Unit) : Prop :=
  ∃ r d, Sound i s r d ∧ ∀ z, Prefix.Variant i s z → act.run z = some (r,d.apply z)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {a : Int} {act : Walk.Action Unit}

noncomputable def scanRep (a : Int) (width : Nat) (want : BitVec 1)
    (act : Walk.Action Unit) : Prefix.PM Unit := do
  let old := (← get).RFLAGS
  try
    scanLoop a width want act old
  catch exception =>
    match exception with
    | .raised (.Exception_Info e) =>
      modify ({ · with RFLAGS := old })
      throw (.raised (↑({
        vector := e.vector,
        linear_address := e.linear_address,
        error_code := e.error_code
      } : Exception_Info) : X86.Exception))
    | _ => throw exception

theorem scanRep_step (hs : Prelude.UnitStringStride inst) (ha : AddressSize a)
    (width : Nat) (want : BitVec 1) (it : Iteration i s act) :
    PartialIteration i s (scanRep a width want act) := by
  have countEq (z : BusCpu) (v : Prefix.Variant i s z) : rcx.read z = rcx.read s := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have flagsEq (z : BusCpu) (v : Prefix.Variant i s z) : z.RFLAGS = s.RFLAGS := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  cases hc : (count a (rcx.read s) == 0) with
  | true =>
    have ok := unchanged s i
    have clear : Sound i s (.ok ()) (initial s).clear := ⟨ok.allowed,ok.flags,ok.stores⟩
    refine ⟨.ok (),_,clear.resume (scanAgain a want (initial s).clear),?_⟩
    intro z v
    unfold scanRep
    rw [partialSpecM_get_bind_run,flagsEq z v]
    apply partialSpecM_tryCatch_run
    have h := scanLoop_empty ha width want act s.RFLAGS (initial s) z
      (by rw [initial_apply v,countEq z v,hc])
    rwa [initial_apply v] at h
  | false =>
    obtain ⟨r,d,ok,step⟩ := it
    cases r with
    | ok _ =>
      have dec : Sound i s (.ok ()) (d.downCX a) := ⟨ok.allowed,ok.flags,ok.stores⟩
      refine ⟨.ok (),_,dec.resume (scanAgain a want (d.downCX a)),?_⟩
      intro z v
      unfold scanRep
      rw [partialSpecM_get_bind_run,flagsEq z v]
      apply partialSpecM_tryCatch_run
      exact scanLoop_ok hs ha width want s.RFLAGS (by rw [countEq z v,hc]) (step z v)
    | error e =>
      obtain ⟨info,rfl,_,_⟩ := (ok.allowed e rfl).hardware
      refine ⟨_,{d with flags := s.RFLAGS},⟨ok.allowed,.refl _,ok.stores⟩,?_⟩
      intro z v
      have err := scanLoop_error hs ha width want s.RFLAGS (by rw [countEq z v,hc]) (step z v)
      unfold scanRep
      rw [partialSpecM_get_bind_run,flagsEq z v,partialSpecM_tryCatch_run_error _ _ err]
      rfl

variable {ip : Addr} {c : Instruction_Context} {n j width : Nat} {x : BitVec 8} {keep : Bool}

theorem liftPartial (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    {p : Prefix.PM Unit} (it : PartialIteration i (beginAt s j (ip + 1)) p)
    (run : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      p.run (beginAt z j (ip + 1))) : PathReplay i s := by
  obtain ⟨r,u,h,step⟩ := it
  let update : Walk.Action Unit := ExceptT.mk (fun z => (r,u.apply z))
  have total : Iteration i (beginAt s j (ip + 1)) update := ⟨r,u,h,fun _ _ => rfl⟩
  refine liftIteration op d (Canonical.next (k := 1) (op.low d) (by decide)) total ?_
  intro z v
  exact (run z v).trans (step _ (beginVariant v j (ip + 1)))

theorem scanTransfer (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OrdinaryData s) (w : Size width) (want : BitVec 1)
    (run : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      if c.lock_prefix_present then some (.error Prefix.ud,afterFetches z j)
      else (scanRep c.address_size width want (body c width .scan)).run (beginAt z j (ip + 1))) :
    PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    refine (op.ud d.ready ?_).path
    intro z v
    have result := run z v
    rw [lock] at result
    exact result
  | false =>
    have ha : AddressSize c.address_size := op.legacy.2.2.symm ▸ addressSize c
    have it := body_step d extra op.legacy w .scan j (ip + 1) s.Repeat_String_Operation
    refine liftPartial op d (scanRep_step (stride d) ha width want it) ?_
    intro z v
    have result := run z v
    rw [lock] at result
    exact result

end Kernel.Proofs.Direct.UserInstr.Strings
