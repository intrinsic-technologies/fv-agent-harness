import Harness.Proofs.HighCloseOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
open Transport (CertWalk CertCursor SafeReturn)
open Doc
open Doc.Close (Base Counters Restart movedRange nestRange preserveCursor saveControl)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j a n d kind : Nat} {xs : Bytes} {b : UInt8}

def Resumed (s t : X86.State σ) (n i j d : Nat) (xs : Bytes) :=
  if d < 64 ∧ i < 65536 then
    ∃ u, Doc.Begin s u n (i+1) j d xs ∧ Changed t.external u.external (Restart s) ∧ CertWalk s u
  else ∃ u, ReplyDone s u [] ∧ CertWalk s u

variable [Separate σ] [StackModel σ]

theorem restart (exit : HighEpilogue) (p : Doc.Core s t 0x3720 n j xs) (info : Counters s t.external n i)
    (dep : gpr t 8 = BitVec.ofNat 64 d) (le : d ≤ 64)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    Resumed s t n i j d xs := by
  have addr : gpr t 5 + (-72#64) = frameAt s 72 := by rw [p.bp]; rfl
  obtain ⟨a,wa⟩ := x3720 (p.site reduceFound) (wrSlot p.toInReply addr (by decide) (by decide))
  obtain ⟨pa,fixA,da,slot⟩ := saveControl p info.fixed wa.toPutBlock addr (.inr rfl)
  obtain ⟨b,hb,gb,fb⟩ := x3724 (CertCursor.start (pa.site reduceFound))
  obtain ⟨c,hc,gc⟩ := x3728 hb
  rw [fb,dword,wa.regs,dep,u32_narrow,show (0x40 : BitVec 32) = BitVec.ofNat 32 64 by rfl,
    Fields.beq32 (by omega) (by decide)] at hc
  have pc := pa.later hc.toCursor (by intro r _; rw [gc,gb])
  have walkC := walk.join (.cons wa.cert hc.cert)
  unfold Resumed
  by_cases full : d = 64
  · rw [beq_iff_eq.mpr full] at pc
    rw [ite_eq_right (by omega)]
    exact Checked.InReply.reject ⟨pc.toInReply,safe,walkC⟩ exit
  rw [beq_eq_false_iff_ne.mpr full] at pc
  have row : memLoad c.external (gpr c 5 + (-48#64)) 64 = BitVec.ofNat 64 i := by
    rw [hc.mem,pc.bp]
    exact (Doc.untouched p.args da (by decide) (by decide : 48 ≤ 480) (by decide)).trans info.row
  obtain ⟨e,he,ge,fe⟩ := x372e (CertCursor.start (pc.site reduceFound)) (pc.read 48 8 (by decide) (by decide))
  have pe := pc.later he.toCursor (by intro r _; rw [ge])
  obtain ⟨f,hf,gf,ff⟩ := x3736 he (pe.read 64 8 (by decide) (by decide))
  have high := info.high
  have condF : cond f 2 = decide (i < 65536) := by
    rw [ff,fe,row,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have nextRow : memLoad e.external (gpr e 5 + (-64#64)) 64 = BitVec.ofNat 64 (i+1) := by
    rw [he.mem,hc.mem,pe.bp]
    exact (Doc.untouched p.args da (by decide) (by decide : 64 ≤ 480) (by decide)).trans info.next
  rw [nextRow] at gf
  have pf := pc.later hf.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge] <;> rfl)
  have dest : gpr f 5 + (-48#64) = frameAt s 48 := by rw [pf.bp]; rfl
  obtain ⟨g,wg,flags⟩ := x373a (pf.site reduceFound)
    (wrSlot pf.toInReply dest (by decide) (by decide))
  obtain ⟨pg,fixG,dg,last⟩ := saveControl pf (by rw [hf.mem,hc.mem]; exact fixA) wg.toPutBlock dest (.inl rfl)
  obtain ⟨h,hh,gh⟩ := x373e (CertCursor.start (pg.site reduceFound))
  have condG : cond g 2 = cond f 2 := by rw [CoreTransfer.cond,CoreTransfer.cond,flags]
  rw [condG,condF] at hh
  have ph := pg.later hh.toCursor (by intro r _; rw [gh])
  have walkH := walkC.join (hf.cert.join (.cons wg.cert hh.cert))
  by_cases limit : i < 65536
  · rw [decide_eq_true limit] at ph
    rw [ite_eq_left ⟨by omega,limit⟩]
    rw [hf.mem,hc.mem] at dg
    refine ⟨h,⟨ph,by rw [hh.mem]; exact fixG,?_,?_,by omega,by omega,by omega⟩,?_,walkH⟩
    · rw [hh.mem,last,gf]; rfl
    · rw [hh.mem,Doc.untouched p.args dg (by decide) (by decide : 72 ≤ 480) (by decide),slot,dep]
    · rw [hh.mem]
      exact (da.widen (fun _ m => .inr m)).trans (dg.widen (fun _ m => .inl m))
  · rw [decide_eq_false limit] at ph
    rw [ite_eq_right (by omega)]
    obtain ⟨v,hv,gv⟩ := x3744 (CertCursor.start (ph.site reduceFound))
    have pv := ph.later hv.toCursor (by intro r _; rw [gv])
    exact Checked.InReply.reject ⟨pv.toInReply,safe,walkH.join hv.cert⟩ exit

def PushResult (s t : X86.State σ) (n i j d : Nat) (xs : Bytes) : Prop :=
  if d + 1 < 64 ∧ i < 65536 then
    ∃ u, Doc.Begin s u n (i+1) j (d+1) xs ∧
      Changed t.external u.external (fun k => Restart s k ∨ SpanAt (nest s d) 4 k) ∧
      field32 u.external (nest s d) i ∧ CertWalk s u
  else ∃ u, ReplyDone s u [] ∧ CertWalk s u

theorem push (exit : HighEpilogue) (p : Base s t 0x370f n i j d xs)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) : PushResult s t n i j d xs := by
  have more := p.more
  obtain ⟨a,ha,ga⟩ := x370f (CertCursor.start (p.site reduceFound))
  obtain ⟨b,hb,gb⟩ := x3712 ha
  rw [dword,p.dep,u32_narrow,u32_widen (by omega)] at ga
  have dep : dword a 8 = BitVec.ofNat 32 d := by
    rw [dword,ga,setReg,ite_eq_right (by decide),p.dep,u32_narrow]
  rw [dep,show BitVec.ofNat 32 d + 1 = BitVec.ofNat 32 (d+1) by rw [BitVec.ofNat_add]; rfl,
    u32_widen (by omega)] at gb
  have pb := p.toCore.later hb.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gb,ga] <;> rfl)
  obtain ⟨c,hc,gc⟩ := x3715 hb (pb.read 48 8 (by decide) (by decide))
  have row : memLoad b.external (gpr b 5 + (-48#64)) 64 = BitVec.ofNat 64 i := by
    rw [pb.bp,hb.mem]; exact p.row
  rw [row] at gc
  have pc := p.toCore.later hc.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga] <;> rfl)
  have addr : gpr c 5 + (gpr c 2 <<< (2 : Nat)) + (-480#64) = nest s d := by
    rw [pc.bp,gc,gb,ga]; rfl
  obtain ⟨e,put⟩ := x3719 (pc.site reduceFound)
    (by rw [addr]; exact pc.loaded.write (nestArea p.args more))
  rw [addr] at put
  have := p.args.depth
  have := p.args.room.2
  have := nestNat p.args more
  have := p.args.localNat 88 (by decide)
  have q := pc.put put.toPutBlock (by omega) (by unfold ReplyLocal SpanAt; intros; omega)
  have ch : Changed c.external e.external (SpanAt (nest s d) 4) := by
    rw [put.mem]; exact change _ _ _ (by omega)
  have pe := preserveCursor pc q ch put.regs (nestRange p.args more)
    (by unfold Moved Doc.pos SpanAt; intros; omega)
  have top : field32 e.external (nest s d) i := by
    have self : memLoad e.external (nest s d) 32 = dword c 6 := by
      rw [put.mem]; exact pc.loaded.self (s := c) _ _ (nestArea p.args more) (by decide) (by decide)
    rw [field32,self,dword,gc,setReg,ite_eq_left rfl,u32_narrow]
  rw [hc.mem] at ch
  have info := p.counters.move p.args ch (nestRange p.args more)
  have result := restart exit pe info (d := d+1) (by rw [put.regs,gc,gb]; rfl)
    (by omega) safe (walk.join (hc.cert.join (.one put.cert)))
  unfold Resumed at result
  unfold PushResult
  split
  · rename_i room
    rw [ite_eq_left room] at result
    obtain ⟨u,start,delta,cert⟩ := result
    refine ⟨u,start,(ch.widen (fun _ h => .inr h)).trans (delta.widen (fun _ h => .inl h)),?_,cert⟩
    have := p.args.localNat 48 (by decide)
    have := p.args.localNat 72 (by decide)
    rw [field32,delta.load _ _ (by omega) (by unfold Restart SpanAt; intros; omega)]
    exact top
  · rename_i full
    rw [ite_eq_right full] at result
    exact result

theorem comma (exit : HighEpilogue) (p : Doc.Close.Parent s t 0x3749 n i j d (b::xs))
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    if i < 65536 then
      ∃ u, Doc.Begin s u n (i+1) (j+1) (d+1) xs ∧
        Changed t.external u.external (fun k => Restart s k ∨ Moved s k) ∧ CertWalk s u
    else ∃ u, ReplyDone s u [] ∧ CertWalk s u := by
  obtain ⟨c,hc,gc⟩ := x3749 (CertCursor.start (p.site reduceFound))
  have pc := p.toInReply.later hc.toCursor (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨e,we⟩ := x374c (pc.site reduceFound)
    (wrSlot pc (k := 88) (by rw [pc.bp]; rfl) (by decide) (by decide))
  obtain ⟨pe,scan,same⟩ := Doc.consume p.toInReply p.cursor hc.toCursor (by rw [gc]; rfl)
    (fun r ne => by rw [gc,setReg,ite_eq_right ne]) we.toPutBlock
  have flags : Doc.Flags e n := p.regs.move (by
    rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact same _ (by decide))
  have core : Doc.Core s e 0x3750 n (j+1) xs := ⟨pe.toInReply,flags,scan,by
    have := p.lenRaw; rw [List.length_cons] at this; omega⟩
  obtain ⟨f,hf,gf⟩ := x3750 (CertCursor.start (pe.site reduceFound))
  obtain ⟨g,hg,gg⟩ := x3753 hf
  have pg := core.later hg.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gg,gf] <;> rfl)
  have ctr : Counters s g.external n i := by
    rw [hg.mem]; exact p.ctr.move p.args pe.diff (movedRange s)
  have step := Closing.restart exit pg ctr (d := d+1)
    (by rw [gg,gf,setReg,ite_eq_left rfl,same 15 (by decide),p.depth]) (Nat.le_of_lt p.more)
    safe (walk.join (hc.cert.join (.cons we.cert hg.cert)))
  unfold Resumed at step
  split
  · rename_i room
    rw [ite_eq_left ⟨p.more,room⟩] at step
    obtain ⟨u,start,delta,cert⟩ := step
    rw [hg.mem] at delta
    exact ⟨u,start,(pe.diff.widen (fun _ h => .inr h)).trans (delta.widen (fun _ h => .inl h)),cert⟩
  · rename_i full
    rw [ite_eq_right (fun h => full h.2)] at step
    exact step

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
