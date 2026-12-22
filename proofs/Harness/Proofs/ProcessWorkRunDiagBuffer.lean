import Harness.Proofs.ProcessWorkRunDiagOps
import Harness.Proofs.ProcessResultsEpilogue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent ToolsShared ToolsEffects
open JobChannel.Controller (word natWord)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU} {sp addr : Word} {n k pc : Nat} {P : Nat → Prop}

def descriptor (sp : Word) := sp + 24
def storage (sp : Word) := sp + 64

structure Stack (sp : Word) : Prop where
  low : 0x103ef0408 ≤ sp.toNat
  high : sp.toNat + 0xd0 ≤ 0x103ff0000

theorem Stack.locations (h : Stack sp) :
    (descriptor sp).toNat = sp.toNat + 24 ∧
    (descriptor sp + 8).toNat = sp.toNat + 32 ∧
    (descriptor sp + 16).toNat = sp.toNat + 40 ∧
    (descriptor sp + 24).toNat = sp.toNat + 48 ∧
    (storage sp).toNat = sp.toNat + 64 := by
  have hi := h.high
  unfold descriptor storage
  simp only [BitVec.add_assoc]
  exact ⟨bump_nat sp 24 (by omega),bump_nat sp 32 (by omega),
    bump_nat sp 40 (by omega),bump_nat sp 48 (by omega),bump_nat sp 64 (by omega)⟩

theorem Stack.areas (h : Stack sp) :
    Area (descriptor sp) 8 ∧ Area (descriptor sp + 8) 8 ∧
    Area (descriptor sp + 16) 8 ∧ Area (descriptor sp + 24) 4 ∧ Area (storage sp) 64 := by
  obtain ⟨d,a,b,c,f⟩ := h.locations
  obtain ⟨low,high⟩ := h
  exact ⟨.inr (by omega),.inr (by omega),.inr (by omega),.inr (by omega),.inr (by omega)⟩

theorem Stack.atData (h : Stack sp) (fits : n + k ≤ 64) :
    (storage sp + word n).toNat = sp.toNat + 64 + n ∧ Area (storage sp + word n) k := by
  have lo := h.low
  have hi := h.high
  have start := h.locations.2.2.2.2
  have eq : (storage sp + word n).toNat = (storage sp).toNat + n :=
    bump_nat (storage sp) n (by omega)
  exact ⟨by omega,.inr (by omega)⟩

structure Buffer (sp : Word) (s : CPU) (n : Nat) : Prop where
  stack : Stack sp
  image : Loaded s.external
  pointer : memLoad s.external (descriptor sp) 64 = storage sp
  count : memLoad s.external (descriptor sp + 8) 64 = word n
  capacity : memLoad s.external (descriptor sp + 16) 64 = 64
  fits : n ≤ 63

theorem Buffer.same (buf : Buffer sp s n) (mem : t.external = s.external) : Buffer sp t n :=
  ⟨buf.stack,by rw [mem]; exact buf.image,by rw [mem]; exact buf.pointer,
    by rw [mem]; exact buf.count,by rw [mem]; exact buf.capacity,buf.fits⟩

theorem Buffer.keep (buf : Buffer sp s n) (delta : Changed s.external t.external P)
    (away : ∀ j, P j → j < sp.toNat + 24 ∨ sp.toNat + 48 ≤ j) : Buffer sp t n := by
  obtain ⟨p,a,b,_,_⟩ := buf.stack.locations
  have hi := buf.stack.high
  refine ⟨buf.stack,delta.live buf.image,?_,?_,?_,buf.fits⟩
  · rw [delta.load _ _ (by omega) (by intro j lo lt hit; have := away j hit; omega),buf.pointer]
  · rw [delta.load _ _ (by omega) (by intro j lo lt hit; have := away j hit; omega),buf.count]
  · rw [delta.load _ _ (by omega) (by intro j lo lt hit; have := away j hit; omega),buf.capacity]

theorem Buffer.update (buf : Buffer sp s n) (fits : k ≤ 63)
    (mem : t.external = memStore s.external (descriptor sp + 8) (word k)) :
    Buffer sp t k ∧ Changed s.external t.external (SpanAt (descriptor sp + 8) 8) := by
  obtain ⟨p,a,b,_,_⟩ := buf.stack.locations
  have hi := buf.stack.high
  have lo := buf.stack.low
  have delta : Changed s.external t.external (SpanAt (descriptor sp + 8) 8) := by
    rw [mem]
    exact change _ _ _ (by omega)
  refine ⟨⟨buf.stack,delta.live buf.image,?_,?_,?_,fits⟩,delta⟩
  · rw [delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),buf.pointer]
  · rw [mem]
    exact buf.image.self _ _ buf.stack.areas.2.1 (by decide) (by decide)
  · rw [delta.load _ _ (by omega) (by unfold SpanAt; intros; omega),buf.capacity]

private theorem store {width : Nat} {value : BitVec width} (h : Loaded s.external)
    (write : ToolsTrace.PutBlock s t pc addr value)
    (area : Area addr (width/8)) (low : 0x10000c000 ≤ addr.toNat)
    (whole : width % 8 = 0 := by decide) (small : width ≤ 128 := by decide) :
    Binary.Site body209a t pc ∧ Loaded t.external ∧ memLoad t.external addr width = value ∧
      Changed s.external t.external (SpanAt addr (width/8)) := by
  have delta : Changed s.external t.external (SpanAt addr (width/8)) := by
    rw [write.mem]
    exact change _ _ _ ⟨low,by unfold Area at area; omega⟩
  have mem := delta.live h
  refine ⟨⟨write.ready,write.rip,ToolsShared.wide,mem.code body209aFound⟩,mem,?_,delta⟩
  rw [write.mem]
  exact h.self _ _ area whole small

theorem prepare (site : Binary.Site body209a s 0x2143) (image : Loaded s.external)
    (room : Stack sp) (rsp : stackPtr s = sp) (rbp : gpr s 5 = sp + 0xc0) :
    ∃ t, ToolsTrace.LocalPath body209a s t ∧ Binary.Site body209a t 0x2182 ∧
      Buffer sp t 0 ∧ stackPtr t = sp ∧ gpr t 5 = sp + 0xc0 ∧ gpr t 3 = gpr s 0 ∧
      gpr t 14 = descriptor sp ∧ gpr t 7 = descriptor sp ∧ gpr t 6 = 0x1000032b3 := by
  have low := room.low
  have high := room.high
  obtain ⟨off,off8,off16,off24,_⟩ := room.locations
  obtain ⟨area,area8,area16,area24,_⟩ := room.areas
  obtain ⟨a,pa,err,ptr,sa,ba⟩ := base site
  have ma : Loaded a.external := by rw [pa.mem]; exact image
  have dest : gpr a 5 + (-0xa8#64) = descriptor sp := by rw [ba,rbp,BitVec.add_assoc] <;> rfl
  have data : gpr a 0 = storage sp := by rw [ptr,rbp,BitVec.add_assoc] <;> rfl
  obtain ⟨b,pb⟩ := store214a pa.toSite (ma.write (by rw [dest]; exact area))
  have path := pb.path pa
  rw [dest,data] at pb
  obtain ⟨sb,mb,first,_⟩ := store ma pb area (by omega)
  have next8 : gpr b 5 + (-0xa0#64) = descriptor sp + 8 := by
    rw [pb.regs,ba,rbp,descriptor,BitVec.add_assoc,BitVec.add_assoc] <;> rfl
  obtain ⟨c,pc⟩ := store2151 sb (mb.write (by rw [next8]; exact area8))
  have second := pc.path sb.tracked
  rw [next8] at pc
  obtain ⟨sc,mc,count,dc⟩ := store mb pc area8 (by omega)
  have next16 : gpr c 5 + (-0x98#64) = descriptor sp + 16 := by
    rw [pc.regs,pb.regs,ba,rbp,descriptor,BitVec.add_assoc,BitVec.add_assoc] <;> rfl
  obtain ⟨d,pd⟩ := store215c sc (mc.write (by rw [next16]; exact area16))
  have third := pd.path sc.tracked
  rw [next16] at pd
  obtain ⟨sd,md,cap,dd⟩ := store mc pd area16 (by omega)
  have next24 : gpr d 5 + (-0x90#64) = descriptor sp + 24 := by
    rw [pd.regs,pc.regs,pb.regs,ba,rbp,descriptor,BitVec.add_assoc,BitVec.add_assoc] <;> rfl
  obtain ⟨e,pe⟩ := store2167 sd (md.write (by rw [next24]; exact area24))
  have fourth := pe.path sd.tracked
  rw [next24] at pe
  obtain ⟨se,me,_,de⟩ := store md pe area24 (by omega)
  have buf : Buffer sp e 0 := by
    refine ⟨room,me,?_,?_,?_,by decide⟩
    · rw [de.load _ _ (by omega) (by unfold SpanAt; intros; omega),
        dd.load _ _ (by omega) (by unfold SpanAt; intros; omega),
        dc.load _ _ (by omega) (by unfold SpanAt; intros; omega),first]
    · rw [de.load _ _ (by omega) (by unfold SpanAt; intros; omega),
        dd.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
      exact count
    · rw [de.load _ _ (by omega) (by unfold SpanAt; intros; omega),cap] <;> rfl
  obtain ⟨t,pt,src,tmp,arg,save,st,bt⟩ := textArgs se
  have g : gpr e = gpr a := pe.regs.trans (pd.regs.trans (pc.regs.trans pb.regs))
  exact ⟨t,path.join (second.join (third.join (fourth.join pt.route))),pt.toSite,
    buf.same pt.mem,st.trans ((congrFun g 4).trans (sa.trans rsp)),
    bt.trans ((congrFun g 5).trans (ba.trans rbp)),save.trans ((congrFun g 3).trans err),
    by rw [tmp,g,dest],by rw [arg,g,dest],src⟩

end Harness.Proofs.ProcessWorkRun.Diagnostic
