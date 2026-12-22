import Harness.Proofs.Broker.Count
import Harness.Proofs.Broker.Calls

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
variable [DataModel σ] {root : X86.State σ} {cap i : Nat} {cover live failed drain : Bool}

structure Context (s : X86.State σ) (cap i : Nat) (cover failed : Bool) : Prop where
  limit : cap ≤ 16
  turn : i < cap
  count : dword s 5 = BitVec.ofNat 32 cap
  index : dword s 14 = BitVec.ofNat 32 i
  mode : dword s 3 = bit cover
  flag : dword s 12 = bit failed

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Context.same (h : Context s cap i cover failed) (e : Kept s t) :
    Context t cap i cover failed :=
  ⟨h.limit,h.turn,(e.d 5 (by decide)).trans h.count,(e.d 14 (by decide)).trans h.index,
    (e.d 3 (by decide)).trans h.mode,(e.d 12 (by decide)).trans h.flag⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Context.value (h : Context s cap i cover failed) : (dword s 14).toNat = i := by
  have := h.limit
  have := h.turn
  rw [h.index]
  change i % 2^32 = i
  omega

def marker (live : Bool) : BitVec 8 := if live then 1 else 0

structure Exchange (s : X86.State σ) (cap i : Nat) (cover live failed : Bool) : Prop
    extends Context s cap i cover failed where
  real : octet s 13 = marker live

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Exchange.same (h : Exchange s cap i cover live failed) (e : Kept s t) :
    Exchange t cap i cover live failed :=
  ⟨h.toContext.same e,(e.o 13 (by decide)).trans h.real⟩

structure Pending (s : X86.State σ) (cap i : Nat) (cover live failed : Bool) : Prop
    extends Exchange s cap i cover live failed where
  error : dword s 15 = 1

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Pending.same (h : Pending s cap i cover live failed) (e : Kept s t) :
    Pending t cap i cover live failed :=
  ⟨h.toExchange.same e,(e.d 15 (by decide)).trans h.error⟩

omit [Bindings] in
theorem narrow (v : BitVec 8) (x : Word) : (mergeGPR 8 v x).setWidth 8 = v := by
  rw [Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]

def Continue (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (cap i : Nat) (cover : Bool) (k : Bool → Bool → Program) :=
  ∀ {root s : X86.State σ} {d f}, Point root s 0xb8 →
    Context s cap i cover f → dword s 1 = bit d → Matches root (k d f)

theorem finish (h : Point root s 0xcc) (ret : dword s 15 = bit failed) :
    Matches root (.finish failed) := by
  obtain ⟨t,p,e⟩ := runcc h
  refine p.back (.stop p.ready p.rip ?_)
  simpa [dword,setReg,e] using ret

end JobChannel.Broker.Linked
