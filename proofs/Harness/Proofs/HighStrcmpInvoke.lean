import Harness.Proofs.HighStrcmpInvokeSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsArgs (libSpill CStringAt)
open Transport (CertStep CertWalk HighStrcmp SafeReturn)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
  {t u : X86.State σ} {j n : Nat} {xs ys : Bytes}

private theorem compareEither (w : Invoke t u 0xe0 j) (cmp : HighStrcmp)
    (call : CertStep t u) (left : CText t.external (gpr t 7) xs)
    (right : CText t.external (gpr t 6) ys ∨ ∃ n, Fields.CName n ys ∧ gpr t 6 = pcAt n)
    (safe : SafeReturn (pcAt j)) :
    ∃ v x, After t v j x ∧ Changed t.external v.external (Spills t 2) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ CertWalk t v := by
  have := w.depth
  have := w.spNat
  have := w.args.room.2
  have room : Room u := by unfold Room; omega
  have := room.push
  have d : Changed t.external (libSpill u) (Spills t 2) :=
    (w.diff.widen (by unfold Spills; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Spills; intros; omega))
  have layout := libLayout room w.args.loaded w.args.target Ulib.strcmpFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u →
      CStringAt t' (gpr u 7) xs ∧ CStringAt t' (gpr u 6) ys := by
    intro t' mem
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    have live : Loaded t'.external := mem.symm ▸ (spill room).live w.args.loaded
    have one {x : Word} {bs : Bytes} (input : CText t.external x bs) : CStringAt t' x bs := by
      have := input.lo
      have := input.hi
      exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold Spills; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
        (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
    refine ⟨one left,?_⟩
    rcases right with text | ⟨n,name,arg⟩
    · exact one text
    · rw [arg]
      have ro : Constants t'.external :=
        mem.symm ▸ w.constants.move (spill room) (by unfold SpanAt; intros; omega)
      exact ro.string name.pin name.clean
  have top : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,r,ret,walk,result⟩ := cmp (by rw [top]; exact safe) (w.site Ulib.strcmpFound) layout src
  have done : Back u v v.external (gpr v 0) :=
    ⟨ret.path.path,ret.rip,ret.ready,ret.sp,rfl,ret.saved,rfl⟩
  refine ⟨v,_,w.back done,ret.mem.symm ▸ d,?_,.cons call (Transport.DecoderScope.ofLow ret.path walk)⟩
  rw [dword,ret.value,low32]
  exact result

theorem Invoke.certStrcmp (w : Invoke t u 0xe0 j) (cmp : HighStrcmp)
    (call : CertStep t u) (left : CText t.external (gpr t 7) xs)
    (right : Fields.CName n ys) (arg : gpr t 6 = pcAt n)
    (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v x, After t v j x ∧ Changed t.external v.external (Spills t 2) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ CertWalk t v :=
  compareEither w cmp call left (.inr ⟨n,right,arg⟩) safe

theorem Invoke.certCompareStrings (w : Invoke t u 0xe0 j) (cmp : HighStrcmp)
    (call : CertStep t u) (left : CText t.external (gpr t 7) xs)
    (right : CText t.external (gpr t 6) ys)
    (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v x, After t v j x ∧ Changed t.external v.external (Spills t 2) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ CertWalk t v :=
  compareEither w cmp call left (.inl right) safe

end

theorem highStrcmpInvoke : HighStrcmpInvoke :=
  ⟨@Invoke.certStrcmp,@Invoke.certCompareStrings⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
