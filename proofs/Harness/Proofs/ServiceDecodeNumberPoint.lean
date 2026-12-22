import Harness.Proofs.ServiceDecodeDecimal
import Harness.Proofs.SpecSupport.Service.DecodeNumberScan

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
open _root_.JobChannel.Harness
open Provider (digitByte)
variable {xs ys zs ds : Bytes} {n k : Nat} {neg nz frac : Bool} {c : UInt8}
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsArgs (slotSP)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v w : X86.State σ} {i j pc next a stop : Nat} {b : UInt8} {z : Word}

def Complete (s t : X86.State σ) (i stop : Nat) : Piece → Prop
  | none => ∃ u, ReplyDone s u []
  | some (k,xs) => ∃ u, Finish s t u i (stop - xs.length) k

def Stable (u v : X86.State σ) := ∀ r, r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
    r = 9 ∨ r = 11 ∨ r = 14 ∨ r = 15 → gpr v r = gpr u r

def Live (t u : X86.State σ) := gpr u 10 = gpr t 10 ∧ gpr u 13 = gpr t 13

structure Point (s t u : X86.State σ) (i pc j : Nat) (xs : Bytes) : Prop
    extends InReply s u pc 0 where
  rowPos : 0 < i
  rowMax : i ≤ 65536
  fit : j + xs.length ≤ 4194304
  src : Resident u.external (rawAt j) xs
  last : gpr u 9 = rawAt (j+xs.length)
  ptr : memLoad u.external (frameAt s 88) 64 = rawAt j
  base : gpr t 10 = values
  index : gpr t 15 = rowIndex i
  deltaNum : Changed t.external u.external (Writes s i)
  kept : Stable t u

theorem Start.begin (p : Start s t i j xs) :
    Point s t t i (if xs.head? = some 45 then 0x348b else 0x3494) j xs :=
  ⟨p.toInReply,p.rowPos,p.rowMax,p.fit,p.src,p.last,p.ptr,p.base,p.index,.refl,fun _ _ => rfl⟩

theorem Point.step (p : Point s t u i pc j xs)
    (q : Cursor decimalCode u v next) (keep : Stable u v) : Point s t v i next j xs :=
  ⟨p.later q (keep _ (by simp)) (keep _ (by simp)) (keep _ (by simp)),p.rowPos,p.rowMax,
    p.fit,by rw [q.mem]; exact p.src,by rw [keep _ (by simp)]; exact p.last,
    by rw [q.mem]; exact p.ptr,p.base,p.index,by rw [q.mem]; exact p.deltaNum,
    fun r h => (keep r h).trans (p.kept r h)⟩

theorem Point.byte [Separate σ] (p : Point s t u i pc j (b::xs)) :
    DataReadable u (rawAt j) 1 ∧ memLoad u.external (rawAt j) 8 = b.toBitVec := by
  have lim := p.fit
  rw [List.length_cons] at lim
  have := rawAt_nat (i := j) (by omega)
  refine ⟨p.loaded.read (.inl (by omega)),?_⟩
  have x := resident8 p.src 0 (by simp)
  rw [bump_zero] at x
  exact x

theorem Point.ne (p : Point s t u i pc j (b::xs)) : rawAt j ≠ gpr u 9 := by
  have lim := p.fit
  rw [p.last]
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [rawAt_nat (by omega),rawAt_nat lim,List.length_cons] at h
  omega

theorem Point.lt (p : Point s t u i pc j (b::xs)) : (rawAt j).toNat < (gpr u 9).toNat := by
  have lim := p.fit
  rw [p.last,rawAt_nat (by omega),rawAt_nat lim,List.length_cons]
  omega

variable [Separate σ]

theorem Point.room (p : Point s t u i pc j xs) (a : Nat) (loc : a = 88 ∨ a = 56) :
    DataWritable u (gpr u 5 + (-BitVec.ofNat 64 a)) 8 := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat a (by omega)
  rw [p.bp]
  exact p.loaded.write (x := frameAt s a) (.inr (.inl (by omega)))

theorem Point.store (p : Point s t u i pc j xs) (a : Nat) (loc : a = 88 ∨ a = 56)
    (put : PutBlock u v next (gpr u 5 + (-BitVec.ofNat 64 a)) z) :
    InReply s v next 0 ∧ Changed u.external v.external (SpanAt (frameAt s a) 8) ∧
      Changed t.external v.external (Writes s i) ∧ Stable t v ∧
      memLoad v.external (frameAt s a) 64 = z ∧ Resident v.external (rawAt j) xs := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat a (by omega)
  rw [p.bp] at put
  change PutBlock u v next (frameAt s a) z at put
  have ch : Changed u.external v.external (SpanAt (frameAt s a) 8) := by
    rw [put.mem]; exact change _ _ _ (by omega)
  refine ⟨p.put put (by omega) (by unfold ReplyLocal SpanAt; intros; omega),ch,
    p.deltaNum.trans (ch.widen ?_),fun r h => by rw [put.regs]; exact p.kept r h,?_,?_⟩
  · intro l hit
    rcases loc with rfl|rfl
    · exact .inl hit
    · exact .inr (.inl hit)
  · rw [put.mem]
    exact p.loaded.self (s := u) _ _ (.inr (.inl (by omega))) (by decide) (by decide)
  · have := p.fit
    have := rawAt_nat (i := j) (by omega)
    exact ch.bytes p.src (by omega) (by unfold SpanAt; intros; omega)

theorem Point.advance (p : Point s t u i pc j (b::xs))
    (put : PutBlock u v next (gpr u 5 + (-88#64)) z) (eq : z = rawAt (j+1)) :
    Point s t v i next (j+1) xs ∧ Changed u.external v.external (SpanAt (frameAt s 88) 8) := by
  obtain ⟨q,ch,delta,keep,ptr,src⟩ := p.store 88 (.inl rfl) put
  have fit := p.fit
  rw [List.length_cons] at fit
  refine ⟨⟨q,p.rowPos,p.rowMax,by omega,?_,?_,ptr.trans eq,p.base,p.index,delta,keep⟩,ch⟩
  · rw [rawAt,bump_add]
    exact Resident.tail (d := [b]) src
  · rw [put.regs,p.last,List.length_cons,show j+1+xs.length = j+(xs.length+1) by omega]

theorem Point.spill (p : Point s t u i pc j xs)
    (put : PutBlock u v next (gpr u 5 + (-56#64)) z) :
    Point s t v i next j xs ∧ memLoad v.external (frameAt s 56) 64 = z := by
  obtain ⟨q,ch,delta,keep,ptr,src⟩ := p.store 56 (.inr rfl) put
  have := p.args.localNat 88 (by decide)
  have := p.args.localNat 56 (by decide)
  have := p.args.depth
  refine ⟨⟨q,p.rowPos,p.rowMax,p.fit,src,by rw [put.regs,p.last],?_,p.base,p.index,delta,keep⟩,ptr⟩
  rw [ch.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.ptr]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
