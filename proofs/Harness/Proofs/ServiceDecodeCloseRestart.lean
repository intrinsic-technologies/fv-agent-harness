import Harness.Proofs.ServiceDecodeCloseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a n d pc next kind : Nat} {x : Word}
  {xs ys : Bytes} {b : UInt8} {P Q : Nat → Prop} {c : Region}

variable [Separate σ]

theorem saveControl (p : Core s t pc n j xs) (fixed : Fixed s t.external n)
    {y : Word} (w : PutBlock t u next x y) (eq : x = frameAt s k) (slot : k = 48 ∨ k = 72) :
    Core s u next n j xs ∧ Fixed s u.external n ∧
      Changed t.external u.external (SpanAt (frameAt s k) 8) ∧
      memLoad u.external (frameAt s k) 64 = y := by
  obtain ⟨q,ptr⟩ := saveOne p.toInReply w eq (by omega) (by omega)
  have fit := p.cursor.fit
  have := rawAt_nat (i := j) (by omega)
  have := p.args.depth
  have := p.args.localNat k (by omega)
  refine ⟨⟨q.toInReply,p.regs.move (by intro r _; rw [w.regs]),⟨fit,?_,by rw [w.regs,p.cursor.here],
      by rw [w.regs,p.cursor.last],?_⟩,p.lenRaw⟩,
    ⟨keepReset p.args fixed.reset q.diff (by omega),?_,?_⟩,q.diff,ptr⟩
  · exact q.diff.bytes p.cursor.src (by omega) (by unfold SpanAt; intros; omega)
  · exact (untouched p.args q.diff (by omega) (by decide : 88 ≤ 480) (by omega)).trans p.cursor.ptr
  · exact (untouched p.args q.diff (by omega) (by decide : 96 ≤ 480) (by omega)).trans fixed.base
  · exact (untouched p.args q.diff (by omega) (by decide : 80 ≤ 480) (by omega)).trans fixed.last

def Resumed (s t : X86.State σ) (n i j d : Nat) (xs : Bytes) :=
  if d < 64 ∧ i < 65536 then
    ∃ u, Begin s u n (i+1) j d xs ∧ Changed t.external u.external (Restart s)
  else ∃ u, ReplyDone s u []

variable [StackModel σ]

theorem restart (p : Core s t 0x3720 n j xs) (info : Counters s t.external n i)
    (dep : gpr t 8 = BitVec.ofNat 64 d) (le : d ≤ 64) :
    Resumed s t n i j d xs := by
  have addr : gpr t 5 + (-72#64) = frameAt s 72 := by rw [p.bp]; rfl
  obtain ⟨a,wa⟩ := x3720 (p.site reduceFound) (wrSlot p.toInReply addr (by decide) (by decide))
  obtain ⟨pa,fixA,da,slot⟩ := saveControl p info.fixed wa addr (.inr rfl)
  obtain ⟨b,hb,gb,fb⟩ := x3724 (pa.site reduceFound).start
  obtain ⟨c,hc,gc⟩ := x3728 hb
  rw [fb,dword,wa.regs,dep,u32_narrow,show (0x40 : BitVec 32) = BitVec.ofNat 32 64 by rfl,
    Fields.beq32 (by omega) (by decide)] at hc
  have pc := pa.later hc (by intro r _; rw [gc,gb])
  unfold Resumed
  by_cases full : d = 64
  · rw [beq_iff_eq.mpr full] at pc
    rw [ite_eq_right (by omega)]
    exact pc.reject
  rw [beq_eq_false_iff_ne.mpr full] at pc
  have row : memLoad c.external (gpr c 5 + (-48#64)) 64 = BitVec.ofNat 64 i := by
    rw [hc.mem,pc.bp]
    exact (untouched p.args da (by decide) (by decide : 48 ≤ 480) (by decide)).trans info.row
  obtain ⟨e,he,ge,fe⟩ := x372e (pc.site reduceFound).start (pc.read 48 8 (by decide) (by decide))
  have pe := pc.later he (by intro r _; rw [ge])
  obtain ⟨f,hf,gf,ff⟩ := x3736 he (pe.read 64 8 (by decide) (by decide))
  have high := info.high
  have condF : cond f 2 = decide (i < 65536) := by
    rw [ff,fe,row,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have nextRow : memLoad e.external (gpr e 5 + (-64#64)) 64 = BitVec.ofNat 64 (i+1) := by
    rw [he.mem,hc.mem,pe.bp]
    exact (untouched p.args da (by decide) (by decide : 64 ≤ 480) (by decide)).trans info.next
  rw [nextRow] at gf
  have pf := pc.later hf (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge] <;> rfl)
  have dest : gpr f 5 + (-48#64) = frameAt s 48 := by rw [pf.bp]; rfl
  obtain ⟨g,wg,flags⟩ := x373a (pf.site reduceFound)
    (wrSlot pf.toInReply dest (by decide) (by decide))
  obtain ⟨pg,fixG,dg,last⟩ := saveControl pf (by rw [hf.mem,hc.mem]; exact fixA) wg dest (.inl rfl)
  obtain ⟨h,hh,gh⟩ := x373e (pg.site reduceFound).start
  have condG : cond g 2 = cond f 2 := by rw [CoreTransfer.cond,CoreTransfer.cond,flags]
  rw [condG,condF] at hh
  have ph := pg.later hh (by intro r _; rw [gh])
  by_cases limit : i < 65536
  · rw [decide_eq_true limit] at ph
    rw [ite_eq_left ⟨by omega,limit⟩]
    rw [hf.mem,hc.mem] at dg
    refine ⟨h,⟨ph,by rw [hh.mem]; exact fixG,?_,?_,by omega,by omega,by omega⟩,?_⟩
    · rw [hh.mem,last,gf]; rfl
    · rw [hh.mem,untouched p.args dg (by decide) (by decide : 72 ≤ 480) (by decide),slot,dep]
    · rw [hh.mem]
      exact (da.widen (fun _ m => .inr m)).trans (dg.widen (fun _ m => .inl m))
  · rw [decide_eq_false limit] at ph
    rw [ite_eq_right (by omega)]
    obtain ⟨v,hv,gv⟩ := x3744 (ph.site reduceFound).start
    exact (ph.later hv (by intro r _; rw [gv])).reject

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
