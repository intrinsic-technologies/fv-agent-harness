import Harness.Proofs.ServiceDecodeReplyCopy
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

variable {P : Nat → Prop} {n : Nat}

theorem Changed.table (d : Changed m m' P)
    (away : ∀ k, 0x1008a7750 ≤ k → k < 0x1009e7770 → ¬ P k)
    (small : i ≤ 65536) (offset : k ≤ 16)
    (h : field32 m (cell i k) n) : field32 m' (cell i k) n := by
  have := cell_nat small offset
  exact (d.load _ _ (by omega) (fun j lo hi => away j (by omega) (by omega))).trans h

theorem Chain.transport {lo : Nat} {first : Bool} (c : Chain m raw stop i first lo chunks)
    (small : stop ≤ 65537) (d : Changed m m' P)
    (away : ∀ k, 0x1008a7750 ≤ k → k < 0x1009e7770 → ¬ P k) :
    Chain m' raw stop i first lo chunks := by
  induction c with
  | nil => exact .nil
  | cons advance limit space length inside next start finish rest ih =>
    exact .cons advance limit space length inside (d.table away (by omega) (by decide) next)
      (d.table away (by omega) (by decide) start) (d.table away (by omega) (by decide) finish) ih

theorem Retained.transport (h : Retained m raw a stop chunks) (d : Changed m m' P)
    (away : ∀ k, 0x1008a7748 ≤ k → k < 0x100de7778 → ¬ P k) :
    Retained m' raw a stop chunks := by
  have table : ∀ k, 0x1008a7750 ≤ k → k < 0x1009e7770 → ¬ P k :=
    fun j lo hi => away j (by omega) (by omega)
  have := h.bound
  have := h.upper
  have := h.lower
  have x : decoded.toNat = 0x1009e7770 := rfl
  have y : admittedAddr.toNat = 0x1008a7748 := rfl
  have z : arrayAddr.toNat = 0x100de7770 := rfl
  have w : sizeAddr.toNat = 0x100de7774 := rfl
  exact ⟨h.nonempty,h.bound,d.bytes h.copy (by omega) (fun k lo hi => away k (by omega) (by omega)),
    (d.load _ _ (by omega) (fun k lo hi => away k (by omega) (by omega))).trans h.count,
    (d.load _ _ (by omega) (fun k lo hi => away k (by omega) (by omega))).trans h.root,
    (d.load _ _ (by omega) (fun k lo hi => away k (by omega) (by omega))).trans h.size,
    d.table table (by omega) (by decide) h.table,h.lower,h.upper,h.entries.transport h.upper d table⟩

structure Selected (s : X86.State σ) (m : σ) (raw : Bytes) (a stop : Nat) (chunks : List Bytes)
    (n : Nat) : Prop where
  nonempty : 0 < raw.length
  bound : raw.length ≤ 4194304
  input : Resident s.external rawBase raw
  len : dword s 6 = BitVec.ofNat 32 raw.length
  source : memLoad m (frameAt s 112) 64 = rawBase
  count : memLoad m (frameAt s 104) 64 = BitVec.ofNat 64 raw.length
  root : memLoad m (frameAt s 64) 64 = BitVec.ofNat 64 a
  size : field32 m (frameAt s 56) (fragment true chunks).length
  batch : field32 m (frameAt s 476) n
  table : field32 m (cell a 4) stop
  lower : a+1 ≤ stop
  upper : stop ≤ 65537
  entries : Chain m raw stop (a+1) true 0 chunks

theorem Selected.transport (h : Selected s m raw a stop chunks n) (args : ReplyArgs s)
    (d : Changed m m' P)
    (table : ∀ k, 0x1008a7750 ≤ k → k < 0x1009e7770 → ¬ P k)
    (frame : ∀ k, (stackPtr s).toNat ≤ k+488 → k+56 < (stackPtr s).toNat → ¬ P k) :
    Selected s m' raw a stop chunks n := by
  have := args.depth
  have := args.room.2
  have := h.upper
  have := h.lower
  have localLoad (k bits : Nat) (le : k ≤ 480) (sz : bits/8 + 48 ≤ k) :
      memLoad m' (frameAt s k) bits = memLoad m (frameAt s k) bits := by
    have := args.localNat k le
    exact d.load _ _ (by omega) (fun i lo hi => frame i (by omega) (by omega))
  exact ⟨h.nonempty,h.bound,h.input,h.len,
    (localLoad _ _ (by decide) (by decide)).trans h.source,
    (localLoad _ _ (by decide) (by decide)).trans h.count,
    (localLoad _ _ (by decide) (by decide)).trans h.root,
    (localLoad _ _ (by decide) (by decide)).trans h.size,
    (localLoad _ _ (by decide) (by decide)).trans h.batch,
    d.table table (by omega) (by decide) h.table,h.lower,h.upper,h.entries.transport h.upper d table⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
