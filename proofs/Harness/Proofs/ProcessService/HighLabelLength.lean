import Harness.Proofs.ServiceDecodeCallee
import Harness.Proofs.ServiceObservableLibLength
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (libSpill Returned CStringAt)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  [Separate σ] [StackModel σ]
  {t u : X86.State σ} {j : Nat} {bs : Bytes} {P : Nat → Prop}

theorem pushedLength (w : Pushed t u 0xc8 (pcAt j)) (edge : CertStep t u)
    (safe : SafeReturn (pcAt j)) (wide : 0x100100000 ≤ memoryLimit σ)
    (target : (pcAt j).toNat < memoryLimit σ) (input : CText t.external (gpr t 7) bs)
    (room : Room u) (ok : Loaded u.external)
    (d : Changed t.external (libSpill u) P)
    (apart : ∀ k, k < 0x100de7770 → ¬ P k) :
    ∃ v, Returned Ulib.strlenCode u v (libSpill u) (BitVec.ofNat 64 bs.length) ∧
      CertWalk t v ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have layout := libLayout room ok (by rw [retaddr]; exact target) Ulib.strlenFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u → CStringAt t' (gpr u 7) bs := by
    have := input.lo
    have := input.hi
    intro t' mem
    have live : Loaded t'.external := mem.symm ▸ (spill room).live ok
    rw [w.keep 7 (by decide)]
    have bound : (gpr t 7).toNat + (bs ++ [0]).length ≤ 0x100de7770 := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes (by omega)
      (fun k _ hi => apart k (Nat.lt_of_lt_of_le hi bound)))
      (.inr (.inr (.inl (by omega)))),input.clean⟩
  obtain ⟨v,ret,cert⟩ := certStrlenRet ⟨w.ready,w.rip,wide,ok.code Ulib.strlenFound⟩ layout src
    (by rw [retaddr]; exact safe)
  refine ⟨v,ret,.cons edge (DecoderScope.ofLow ret.path cert),?_⟩
  intro r hr
  have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
  exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
