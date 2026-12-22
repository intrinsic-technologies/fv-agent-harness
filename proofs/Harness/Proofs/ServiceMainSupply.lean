import Harness.Proofs.ServiceMainCharge
import Harness.Proofs.ServiceHttpResult
import Harness.Proofs.ServiceHttpReady

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}

open Secure (StartAccess globalEnd TableWord)
variable {lo hi : Nat} {wire : Bytes}

structure Supplies (s : X86.State σ) : Prop where
  tls : Secure.Access s
  start : StartAccess s
  input : WritableRange s inBuf 16396
  space : LineSpace s
  output : WritableRange s rawPtr Http.bodyMax
  empty : ∀ x : Word, 0x10016067c ≤ x.toNat → x.toNat < 0x100164688 →
    PhysicalMemory.read s.external x = some 0
  read : DataReadable s lengthPtr 4
  token : ∀ i, i < 1024 → DataReadable s (bump keyPtr i) 1
  arena : Secure.ZeroArena s.external

theorem Supplies.move (h : Supplies s) (ch : Binary.Change s t lo hi) (high : globalEnd ≤ lo) :
    Supplies t :=
  ⟨h.tls.next ch,h.start.move ch high,h.input.move ch,h.space.move ch,h.output.move ch,
    fun x l r => (ch.other _ (.inl (Nat.lt_of_lt_of_le r (Nat.le_trans (by decide) high)))).trans
      (h.empty _ l r),ch.read h.read,(fun i lt => ch.read (h.token i lt)),
    arenaMove ch (Nat.le_trans (by decide) high) h.arena⟩

theorem Static.inputZero (h : Static root s) (supply : Supplies root) :
    Resident s.external inBuf (List.replicate 16396 0) := by
  intro i lt
  rw [List.length_replicate] at lt
  have addr := History.Machine.addr inBuf i (by change 0x10016067c + i < 2^64; omega)
  change (bump inBuf i).toNat = 0x10016067c + i at addr
  rw [List.getElem_replicate]
  exact (h.input _ (by omega) (by omega)).elim
    (fun eq => eq.trans (supply.empty _ (by omega) (by omega))) id

theorem Static.parser (h : Static root s) (supply : Supplies root) : ParserAccess s :=
  ⟨supply.space.move h.change,supply.output.move h.change,
   clearedInputWord (h.inputZero supply) 16384 (by decide),
   clearedInputWord (h.inputZero supply) 16388 (by decide),
   clearedInputWord (h.inputZero supply) 16392 (by decide)⟩

theorem Static.table {x v : Word} (h : Static root s) (p : TableWord root x v)
    (l : 0x10002e010 ≤ x.toNat) (r : x.toNat + 8 ≤ 0x10002e040) : TableWord s x v := by
  refine ⟨h.change.read p.1,Eq.trans ?_ p.2⟩
  apply memLoad_congr
  intro i lt
  change i < 8 at lt
  unfold memByte
  rw [h.pointers] <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Static.startAccess (h : Static root s) (supply : Supplies root)
    (live : KeyLive s (some bs)) : StartAccess s := by
  obtain ⟨_,_,_,_,mac,res,len⟩ := live.active bs rfl
  obtain ⟨xs,src,size⟩ := supply.start.mac
  have a := supply.start
  exact ⟨a.policy.move h.change (by decide),h.table a.first (by decide) (by decide),
    h.table a.firstSize (by decide) (by decide),h.table a.second (by decide) (by decide),
    h.table a.secondSize (by decide) (by decide),h.table a.protocol (by decide) (by decide),
    h.table a.terminator (by decide) (by decide),
    ⟨mac,⟨fun i lt => h.change.read (src.read i (by omega)),res⟩,len⟩,
    h.change.write a.deadline,h.change.write a.finishBy,h.change.write a.config,h.change.read a.version⟩

theorem Static.keyAt (h : Static root s) (supply : Supplies root)
    (live : KeyLive s (some bs)) : KeyAt s bs := by
  obtain ⟨pos,lim,len,res,_⟩ := live.active bs rfl
  exact ⟨(resident32 len).trans (le32_exact (by omega)),h.change.read supply.read,
    ⟨fun i lt => h.change.read (supply.token i (by omega)),res⟩,pos,lim⟩

theorem Context.area (ctx : Context root s key book) : StackArea s 0x103ef1000 0x103ff0000 :=
  fun _ _ _ l r => ⟨ctx.history.layout.read (.inl (.inr ⟨l,r⟩)),
    ctx.history.layout.write (.inr ⟨l,r⟩)⟩

theorem Provider.body (h : Provider root s key loop wire) :
    BodyAt s (gpr s 0) wire := by
  rw [h.ptr]
  have bound : (History.Machine.Routine.send.output).toNat + wire.length ≤ 0x1008a7744 := by
    change 0x100466740 + _ ≤ _
    have := h.size; omega
  have range : History.Machine.Readable History.Machine.Routine.send.output wire.length :=
    .inl (.inl ⟨by decide,bound⟩)
  exact ⟨⟨fun _ lt => h.ctx.history.layout.read (range.part (by omega)),h.data⟩,by decide,
    Nat.le_trans bound (by decide),h.size.1,h.size.2⟩

structure Posting (root s a : X86.State σ) (key : Option Bytes) (loop : Main.Loop)
    (wire : Bytes) : Prop where
  source : Provider root s key loop wire
  call : Invoke s a 0x1a82 0x4aed 6
  arg : gpr a 3 = rawPtr
  keep : Keep s a [4,7,6,2,3,1]
  ready : PostReady a (pcAt 0x4aed) (key.getD []) wire
  arena : Secure.ZeroArena a.external

end JobChannel.HTTPS.Agent.ServiceElf.Code
