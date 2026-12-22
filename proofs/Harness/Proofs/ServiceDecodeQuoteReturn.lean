import Harness.Proofs.ServiceDecodeQuoteStores
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

def QuoteExit (s : X86.State σ) (i n : Nat) (r : Option (Bytes × Bytes)) : Prop :=
  ∃ t k, i ≤ k ∧ k ≤ n ∧
    Back s t t.external (if r.isSome then 1 else 0) ∧
    Changed s.external t.external (fun j => Spills s 9 j ∨ QuoteWrites s i k j) ∧
    ∀ bs rest, r = some (bs,rest) →
      i+1+bs.length < k ∧
      field32 t.external (gpr s 6) (i+1) ∧
      Resident t.external (tokenAt i) (bs ++ [0]) ∧
      memLoad t.external (gpr s 7+8) 64 = rawAt k ∧
      ∃ tail, k+tail.length = n ∧ Resident t.external (rawAt k) tail ∧ ws tail = rest

variable [Separate σ] [StackModel σ]

theorem quoteReturn (p : Callee s t 0x4374 P)
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j)
    (result : dword t 12 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, Back s u t.external (BitVec.ofNat 64 n) ∧
      Changed s.external u.external (fun j => Spills s 9 j ∨ P j) := by
  obtain ⟨a,ha,ga⟩ := x4374 (p.site quotedFound).start
  obtain ⟨b,hb,gb⟩ := x4377 ha
  have endState : Exiting quotedCode s b 0x437b 6 t.external (BitVec.ofNat 64 n) := by
    refine ⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,result]; exact u32_widen small
  obtain ⟨u,r⟩ := quotedRestore (p.layout off) endState
  exact ⟨u,r,r.mem.symm ▸ p.total⟩

theorem quoteNo (p : Callee s t 0x4374 (QuoteWrites s i k)) (info : QuoteArgs s)
    (zero : gpr t 12 = 0) (le : i ≤ k) (endBound : k ≤ n) (bound : k ≤ 4194304) :
    QuoteExit s i n none := by
  obtain ⟨u,r,d⟩ := quoteReturn (n := 0) p (info.off bound)
    (by rw [dword,zero]; rfl) (by decide)
  exact ⟨u,k,le,endBound,by rw [r.mem]; exact r,d,fun _ _ h => nomatch h⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
