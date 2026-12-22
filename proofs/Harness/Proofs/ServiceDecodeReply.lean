import Harness.Proofs.ServiceDecodeHistory
import Harness.Proofs.ServiceDecodeBindOps
import Harness.Proofs.ServiceDecodeStartOps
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

abbrev rawBase : Word := 0x100fe7db0
abbrev batchBase : Word := 0x1003666b0
abbrev modelBase : Word := 0x10002711c

def frameAt (s : X86.State σ) (k : Nat) := slotSP s 1 + (-BitVec.ofNat 64 k)
def bottom (s : X86.State σ) := slotSP s 6 - 0x1b8

structure ReplyArgs (s : X86.State σ) : Prop where
  loaded : Loaded s.external
  room : FrameRoom s
  depth : 0x103ef1800 ≤ (stackPtr s).toNat
  target : (stackTop s).toNat < memoryLimit σ
  input : gpr s 7 = rawBase
  model : gpr s 2 = modelBase
  out : gpr s 1 = batchBase

abbrev Sentinel (m : σ) := memLoad m 0x1008a7750 32 = 0

def ReplyLocal (s : X86.State σ) (n j : Nat) :=
  ((stackPtr s).toNat ≤ j+2048 ∧ j+48 < (stackPtr s).toNat) ∨
  (0x1008a7744 ≤ j ∧ j < 0x1008a7750) ∨
  (0x1008a7764 ≤ j ∧ j < 0x100de79a4) ∨ (0x1003666b0 ≤ j ∧ j < 0x1003666b0+n)

def ReplyWrites (s : X86.State σ) (n j : Nat) :=
  Spills s 256 j ∨
  (0x1008a7744 ≤ j ∧ j < 0x100de79a4) ∨ (0x1003666b0 ≤ j ∧ j < 0x1003666b0+n)

structure InReply (s t : X86.State σ) (pc n : Nat) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = pcAt pc
  wide : 0x100100000 ≤ memoryLimit σ
  path : Walk s t
  args : ReplyArgs s
  delta : Changed (savedMemory s 6) t.external (ReplyLocal s n)
  bp : gpr t 5 = slotSP s 1
  sp : stackPtr t = bottom s
  len : dword t 3 = dword s 6
  size : n ≤ 1048576

structure ReplyDone (s t : X86.State σ) (bs : Bytes) : Prop where
  result : Back s t t.external (BitVec.ofNat 64 bs.length)
  delta : Changed s.external t.external (ReplyWrites s bs.length)
  bytes : Resident t.external batchBase bs
  size : bs.length ≤ 1048576
  privateData : ∀ x : Word, PrivateByte x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x
  sentinel : Sentinel s.external → Sentinel t.external

variable {n : Nat} {c : Region}

theorem ReplyArgs.localNat (h : ReplyArgs s) (k : Nat) (le : k ≤ 480) :
    (frameAt s k).toNat = (stackPtr s).toNat - 8 - k := by
  have := h.depth
  have v : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq := h.room.sp 1 (by decide)
  rw [frameAt,← BitVec.sub_eq_add_neg,sub_nat (by omega),v,eq]

theorem ReplyArgs.bottomNat (h : ReplyArgs s) :
    (bottom s).toNat = (stackPtr s).toNat - 488 := by
  have := h.depth
  have eq := h.room.sp 6 (by decide)
  rw [bottom,sub_nat (by change 440 ≤ _; omega),eq]
  change _ - 440 = _
  omega

theorem InReply.later (p : InReply s t i n) (q : Cursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3) :
    InReply s u j n :=
  ⟨q.ready,q.rip,p.wide,p.path.join q.path,p.args,q.mem.symm ▸ p.delta,
    bp.trans p.bp,sp.trans p.sp,(congrArg (BitVec.setWidth 32) len).trans p.len,p.size⟩

variable [Separate σ]

theorem InReply.total (p : InReply s t pc n) : Changed s.external t.external (ReplyWrites s n) :=
  ((changeSaved p.args.room 6 (by decide)).widen
    (by intro j h; left; unfold Spills at *; omega)).trans
    (p.delta.widen (by unfold ReplyLocal ReplyWrites Spills; intros; omega))

theorem InReply.loaded (p : InReply s t pc n) : Loaded t.external :=
  p.total.live p.args.loaded

theorem InReply.site (p : InReply s t pc n) (found : c.found image) :
    Binary.Site c t pc := ⟨p.ready,p.rip,p.wide,p.loaded.code found⟩

theorem InReply.read (p : InReply s t pc n) (k j : Nat) (le : k ≤ 480) (sz : j ≤ k) :
    DataReadable t (gpr t 5 + (-BitVec.ofNat 64 k)) j := by
  rw [p.bp]
  have := p.args.localNat k le
  have := p.args.depth
  have := p.args.room.2
  exact p.loaded.read (.inr (.inl (by change 0x103ef1000 ≤ (frameAt s k).toNat ∧
    (frameAt s k).toNat + j ≤ 0x103ff0000; omega)))

theorem InReply.put (p : InReply s t pc n) {bits : Nat} {value : BitVec bits}
    (w : PutBlock t u j x value)
    (loc : 0x10002e000 ≤ x.toNat ∧ x.toNat + bits/8 ≤ 0x103ff0000)
    (fit : ∀ k, SpanAt x (bits/8) k → ReplyLocal s n k) : InReply s u j n := by
  have ch : Changed t.external u.external (SpanAt x (bits/8)) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  exact ⟨w.ready,w.rip,p.wide,p.path.join (walk_one w.next),p.args,p.delta.trans (ch.widen fit),
    by rw [w.regs]; exact p.bp,by change gpr u 4 = _; rw [w.regs]; exact p.sp,
    by rw [dword,w.regs]; exact p.len,p.size⟩

theorem InReply.sentinel (p : InReply s t pc n) (zero : Sentinel s.external) :
    Sentinel t.external := by
  have := p.args.depth
  have := p.size
  have addr : (0x1008a7750 : Word).toNat = 0x1008a7750 := rfl
  unfold Sentinel
  rw [p.delta.load _ _ (by omega) (by unfold ReplyLocal; intros; omega),
    (changeSaved p.args.room 6 (by decide)).load _ _ (by omega) (by unfold Spills; intros; omega)]
  exact zero

theorem InReply.done [StackModel σ] (p : InReply s t 0x3fa9 bs.length)
    (size : dword t 15 = BitVec.ofNat 32 bs.length) (out : Resident t.external batchBase bs) :
    ∃ u, ReplyDone s u bs ∧ u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x3fa9 (p.site bindingFound).start
  obtain ⟨b,hb,gb⟩ := x3fac ha
  have bound := p.size
  have := p.args.depth
  have layout := restore p.args.room p.args.loaded p.args.target p.delta (by
    unfold ReplyLocal; intros; omega)
  have exit : Exiting bindingCode s b 0x3fb3 6 t.external (BitVec.ofNat 64 bs.length) := by
    refine ⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 0x1b8 = _
      rw [p.sp,bottom,BitVec.sub_add_cancel]
    · rw [gb,ga,size]; exact u32_widen (by omega)
  obtain ⟨u,h⟩ := bindingRestore layout exit
  have d : Changed s.external u.external (ReplyWrites s bs.length) := h.mem.symm ▸ p.total
  refine ⟨u,⟨?_,d,h.mem.symm ▸ out,p.size,?_,?_⟩,h.mem⟩
  · rw [h.mem]; exact h
  · intro x hx
    exact d.keep x (by unfold ReplyWrites Spills; unfold PrivateByte at hx; omega)
  · rw [h.mem]; exact p.sentinel

end JobChannel.HTTPS.Agent.ServiceElf.Decode
