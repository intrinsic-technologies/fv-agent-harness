import Harness.Proofs.ServiceHighPostPrivateHeaderCalls
import Harness.Proofs.ProcessTransportBufferPrivateSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http Http.Cpu ServiceElf.Ops
open Secure (globalEnd Point)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes} {ra : Word}

open Buffer (Appended)
open ToolsArgs (CStringAt)
variable [StackModel σ] [Separate σ]
    {v : X86.State σ} {pre xs : Bytes} {n i m k : Nat} {d : Word}

private theorem appendString (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s i pre) (c : Called s t u m 0x1e8 k)
    (dest : gpr u 7 = Http.Cpu.descriptor s)
    (fits : (pre ++ xs).length < 1408) (pos : 0 < xs.length)
    (src : CStringAt s d xs) (low : d.toNat + xs.length + 1 ≤ 0x1013e8520)
    (ptr : gpr u 6 = d) (safe : SafeReturn (pcAt k))
    (ordinary : ProtectedOffset k := by decide)
    (limit : (pcAt k).toNat < 0x100100000 := by decide) :
    ∃ v, ProtectedWalk u v ∧ Appended u v (pcAt k) (Http.Cpu.descriptor s) (stackPtr s) (used pre) xs ∧
      ((∀ r ∈ ([3,5,14,15] : List Reg), gpr u r = gpr s r) → HeaderStep s v k (pre ++ xs)) := by
  have e := p.enter c dest fits pos
  obtain ⟨str,room⟩ := e.str p.high src low ptr
  have frame : Saved u 0x1e8 1 [pcAt k] :=
    ⟨e.frame.mapped,e.frame.wide,e.frame.ready,e.frame.rip,
      e.frame.bank.free.fewer (by decide),e.frame.bank.used⟩
  obtain ⟨v,app,cert⟩ := g.str frame (Nat.lt_of_lt_of_le limit frame.wide) e.space str room safe
    (by change globalEnd + 8 ≤ _; have := e.distance; omega) ordinary
  exact ⟨v,cert,app,fun keep => e.leave p keep app⟩

private theorem appendBearer (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s 0x1b00 []) (ok : dword s 0 ≠ 0)
    (ro : ReadOnlyMapped s) :
    ∃ t, ProtectedWalk s t ∧ HeaderStep s t 0x1b14 bearer ∧ gpr t 13 = gpr s 13 ∧ gpr t 12 = gpr s 12 := by
  obtain ⟨a,b,call,c,keep,dest,ptr⟩ := Private.bearerCall (savedAt p.frame) ok p.frame.bank.room space
  have str := ro.string ref277dd bearer_clean
  obtain ⟨t,appPath,app,continue_⟩ := Private.appendString g space p c dest
    (by rw [List.length_append,bearer_length]; decide) (by rw [bearer_length]; decide)
    str (by rw [bearer_length]; decide) ptr (by decide)
  refine ⟨t,call.join appPath,continue_ (c.regs keep),?_,?_⟩
  · rw [app.saved 13 (by decide),c.push.keep 13 (by decide),keep 13 (by decide)]
  · rw [app.saved 12 (by decide),c.push.keep 12 (by decide),keep 12 (by decide)]

private theorem appendKey (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s 0x1b14 bearer) (a : KeyAt s key) (addr : gpr s 13 = accessPtr) :
    ∃ t, ProtectedWalk s t ∧ HeaderStep s t 0x1b28 (bearer ++ key) ∧ gpr t 12 = gpr s 12 ∧
      ∃ u, Walk s u ∧ u.RIP = pcAt 0x190 ∧ gpr u 6 = keyPtr ∧
        (gpr u 2).toNat = key.length ∧ ByteSource u keyPtr key ∧
        Appended u t (pcAt 0x1b28) (Http.Cpu.descriptor s) (stackPtr s) (used bearer) key := by
  obtain ⟨b,u,call,path,push,dest,ptr,len,sp,keep⟩ := Private.keyCallFull (savedAt p.frame)
    (by rw [addr]; exact a.read) p.frame.bank.room space
  have c : Called s b u 0x1b23 0x190 0x1b28 := ⟨path,sp,push⟩
  have fits : (bearer ++ key).length < 1408 := by
    rw [List.length_append,bearer_length]
    have := a.bound
    omega
  have e := p.enter c dest fits a.pos
  have high := p.high
  have dist := e.distance
  have src := a.move e.delta (by omega) (by have := (stackPtr s).isLt; omega)
  have arg : gpr u 6 = keyPtr := by rw [ptr,addr]; rfl
  have count : (gpr u 2).toNat = key.length := by
    rw [len,addr]
    change ((memLoad s.external lengthPtr 32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth,a.size,Nat.mod_eq_of_lt (by have := a.bound; omega)]
  have body : keyPtr.toNat + key.length ≤ 0x1013e8520 := by
    have x := a.bound
    have y : keyPtr.toNat + 1024 ≤ 0x1013e8520 := by decide
    omega
  have above := e.space.ranges.2.2.1
  have args : Buffer.Args u (Http.Cpu.descriptor s) (stackPtr s) (used bearer) 1408 key :=
    ⟨e.space,⟨by rw [arg]; exact src.bytes,by rw [arg]; omega,by rw [arg]; left; omega⟩,count⟩
  have frame : Saved u 0x190 1 [pcAt 0x1b28] :=
    ⟨e.frame.mapped,e.frame.wide,e.frame.ready,e.frame.rip,
      e.frame.bank.free.fewer (by decide),e.frame.bank.used⟩
  obtain ⟨t,app,appPath⟩ := g.put frame (Nat.lt_of_lt_of_le (by decide) frame.wide) args (by decide)
    (by change globalEnd + 8 ≤ _; omega) (by decide)
  exact ⟨t,call.join appPath,e.leave p (c.regs keep) app,
    by rw [app.saved 12 (by decide),push.keep 12 (by decide),keep 12 (by decide)],
    u,c.walk,push.rip,arg,count,src.bytes,app⟩

private theorem appendLength (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s 0x1b28 pre) (ro : ReadOnlyMapped s)
    (fits : (pre ++ lengthLabel).length < 1408) :
    ∃ t, ProtectedWalk s t ∧ HeaderStep s t 0x1b3b (pre ++ lengthLabel) ∧ gpr t 13 = Http.Cpu.descriptor t ∧
      gpr t 12 = gpr s 12 := by
  obtain ⟨a,b,call,c,keep,dest,ptr,keepD⟩ := Private.lengthCall (savedAt p.frame) p.frame.bank.room space
  have str := ro.string ref27212 (by decide)
  obtain ⟨t,appPath,app,continue_⟩ := Private.appendString g space p c dest fits (by decide) str (by decide) ptr (by decide)
  have step := continue_ (c.regs keep)
  exact ⟨t,call.join appPath,step,by rw [app.saved 13 (by decide),keepD,step.desc],
    by rw [app.saved 12 (by decide),c.push.keep 12 (by decide),keep 12 (by decide)]⟩

private theorem appendDecimal (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s 0x1b3b pre) (ptr : gpr s 13 = Http.Cpu.descriptor s)
    (val : (dword s 12).toNat = n) (bound : n ≤ bodyMax) (scratch : Scratch s)
    (fits : (pre ++ decimal n).length < 1408) :
    ∃ t, ProtectedWalk s t ∧ HeaderStep s t 0x1b49 (pre ++ decimal n) ∧ gpr t 13 = Http.Cpu.descriptor t ∧
      gpr t 12 = BitVec.ofNat 64 n := by
  obtain ⟨a,u,call,c,keep,dest,arg,num⟩ := Private.decimalCall (savedAt p.frame) p.frame.bank.room space
  have e := p.enter c (dest.trans ptr) fits (decimalPositive n)
  have slots : Buffer.Decimal.Slots u := by
    intro x l r
    have := e.distance
    obtain ⟨read,write⟩ := scratch x (by omega) (by omega)
    exact ⟨e.delta.read read,e.delta.write write⟩
  have word : (dword s 12).setWidth 64 = BitVec.ofNat 64 n := by
    rw [← val,BitVec.ofNat_toNat]
  obtain ⟨t,app,appPath⟩ := g.udec e.frame (Nat.lt_of_lt_of_le (by decide) e.frame.wide)
    e.space (arg.trans word) bound slots (by decide)
    (by change globalEnd + 56 ≤ _; have := e.distance; omega) (by decide)
  have step := e.leave p (c.regs keep) app
  exact ⟨t,call.join appPath,step,by rw [app.saved 13 (by decide),c.push.keep 13 (by decide),
    keep 13 (by decide),ptr,step.desc],by rw [app.saved 12 (by decide),num,word]⟩

private theorem appendSeparator (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s 0x1b49 pre) (ptr : gpr s 13 = Http.Cpu.descriptor s)
    (ro : ReadOnlyMapped s) (fits : (pre ++ separator).length < 1408) :
    ∃ t, ProtectedWalk s t ∧ HeaderStep s t 0x1b58 (pre ++ separator) ∧ gpr t 13 = Http.Cpu.descriptor t ∧
      gpr t 12 = gpr s 12 := by
  obtain ⟨a,u,call,c,keep,dest,arg⟩ := Private.separatorCall (savedAt p.frame) p.frame.bank.room space
  have str := ro.string ref2702b (by decide)
  obtain ⟨t,appPath,app,next⟩ := Private.appendString g space p c (dest.trans ptr) fits (by decide) str (by decide) arg (by decide)
  have step := next (c.regs keep)
  exact ⟨t,call.join appPath,step,by rw [app.saved 13 (by decide),c.push.keep 13 (by decide),
    keep 13 (by decide),ptr,step.desc],
    by rw [app.saved 12 (by decide),c.push.keep 12 (by decide),keep 12 (by decide)]⟩

theorem buildHeader (g : ProtectedBufferGuest)
    (space : globalEnd + 64 ≤ (stackPtr s).toNat) (p : HeaderAt s 0x1b00 []) (ok : dword s 0 ≠ 0)
    (ro : ReadOnlyMapped s) (data : KeyAt s key) (addr : gpr s 13 = accessPtr)
    (val : (dword s 12).toNat = n) (bound : n ≤ bodyMax) (scratch : Scratch s) :
    ∃ t, ProtectedWalk s t ∧ Built s t key n := by
  have full := header_space data.bound bound
  rw [← assemble] at full
  have room : ((bearer ++ key) ++ lengthLabel).length < 1408 ∧
      (((bearer ++ key) ++ lengthLabel) ++ decimal n).length < 1408 := by
    simp only [List.length_append] at full ⊢
    omega
  obtain ⟨a,wa,ha,g13,g12⟩ := Private.appendBearer g space p ok ro
  obtain ⟨b,wb,hb,b12,u,walk,ip,ptr,len,src,app⟩ :=
    Private.appendKey g (by rw [ha.sp]; exact space)
      ha.atEnd (p.moveKey ha data) (g13.trans addr)
  obtain ⟨c,wc,hc,dc,c12⟩ := Private.appendLength g (by rw [(ha.join hb).sp]; exact space)
      hb.atEnd (p.moveRo (ha.join hb) ro) room.1
  have toDigits := (ha.join hb).join hc
  obtain ⟨d,wd,hd,dd,d12⟩ := Private.appendDecimal g (by rw [toDigits.sp]; exact space)
      hc.atEnd dc
    (by rw [dword,c12,b12,g12]; exact val) bound (scratch.move toDigits.change toDigits.sp) room.2
  obtain ⟨t,wt,ht,dt,t12⟩ := Private.appendSeparator g (by rw [(toDigits.join hd).sp]; exact space)
      hd.atEnd dd (p.moveRo (toDigits.join hd) ro) full
  rw [assemble] at ht
  exact ⟨t,wa.join (wb.join (wc.join (wd.join wt))),((toDigits.join hd).join ht),dt,t12.trans d12,
    a,u,b,ha,⟨walk,ip,ptr,len,src,app⟩,(hc.join hd).join ht⟩

theorem sendHeader (p : Secure.Point s 0x1b00 34 []) (b : Built s t key n) :
    ∃ u, ProtectedWalk t u ∧ SendingHeader s t u key n := by
  have q := b.step
  have h := q.atEnd
  have a := h.data
  have addr : gpr t 5 + (-0x40#64) = Http.Cpu.descriptor t + 8 := by
    rw [Http.Cpu.descriptor,BitVec.add_assoc]; rfl
  obtain ⟨v,u,call,c,keep,dest,len⟩ := Private.headerCall (savedAt h.frame)
    (by rw [b.desc]; exact a.overflow) (by rw [overflowWord,b.desc]; exact a.clear)
    (by rw [addr]; exact a.count) h.frame.bank.room
    (by rw [q.sp]; have := p.high; omega)
  have before : Secure.Point v 0x1bb6 14 [] := by
    have sp := c.rsp.trans q.sp
    have ch := q.change.then (Binary.Change.still c.path.mem)
    refine ⟨⟨c.path.mapped,c.path.wide,c.path.ready,c.path.ip,?_,trivial⟩,?_,p.acc.next ch⟩
    · rw [sp]; exact (p.bank.free.fewer (by decide)).move ch
    · rw [sp]; have := p.high; omega
  obtain ⟨point,_,_,distance⟩ := before.push c.push
  rw [c.rsp,q.sp] at distance
  have push := Binary.store c.store (Nat.le_trans h.frame.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at push
  have ch : Binary.Change t u ((stackPtr s).toNat-64) ((Http.Cpu.descriptor s).toNat+16) := by
    have e := a.extent
    rw [q.sp,q.desc] at e
    exact push.expand (by omega) (by omega)
  have ptr : gpr u 7 = stackPtr s := dest.trans (h.aligned.symm.trans q.sp)
  have bytes := a.source.higher push (by rw [q.sp]; exact Nat.le_of_eq distance)
    (by have := a.fits; have := a.room.bound; omega)
  refine ⟨u,call,b,q.walk.join c.walk,point,q.change.then ch,
    by rw [c.sp,pushAddr,BitVec.sub_add_cancel,q.sp],distance,?_,
    by rw [c.push.keep 12 (by decide),keep 12 (by decide),b.length],ptr,
    by rw [ptr,← q.sp]; exact bytes,?_,?_,by rw [ptr]; omega⟩
  · intro r hr
    exact (c.regs keep (by decide) r hr).trans (q.fixed r hr)
  · rw [len,recorded,addr,a.length,a.countValue]
  · rw [ptr,← q.sp]
    have := a.fits
    have large := a.room.bound
    omega

theorem headerEntry (g : ProtectedBufferGuest) (q : BeforeHeader root s ra 0x1b00 key body)
    (yes : dword s 0 ≠ 0) :
    ∃ a u, ProtectedWalk s u ∧ SendingHeader s a u key body.length := by
  obtain ⟨a,build,b⟩ :=
    Private.buildHeader g (by have := q.frame.point.high; omega) q.header yes q.ro q.keyData q.access q.num q.payload.bound q.scratch
  obtain ⟨u,call,sent⟩ := Private.sendHeader q.frame.point b
  exact ⟨a,u,build.join call,sent⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
