import Harness.Proofs.ProcessService.HighHistoryOps
import Harness.Proofs.ProcessService.HighHistorySpec
import Harness.Proofs.ServiceObservableLibCompare

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.History
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope
open Transport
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

structure Along (s t : X86.State σ) (pc : Nat) (bs : Bytes) : Prop
    extends AtHistory s t pc bs where
  cert : CertWalk s t
  safe : SafeReturn (stackTop s)

theorem Along.later (p : Along s t i bs) (q : CertCursor historyCode t u j)
    (sp : gpr u 4 = gpr t 4) (dst : gpr u 3 = gpr t 3) : Along s u j bs :=
  ⟨p.toAtHistory.later q.toCursor sp dst,p.cert.join q.cert,p.safe⟩

variable [Separate σ] [StackModel σ]

theorem Along.finish (p : Along s t 0x4090 bs)
    (size : dword t 15 = BitVec.ofNat 32 bs.length) : ∃ u, HistoryDone s u bs ∧ CertWalk s u := by
  obtain ⟨a,pa,ga⟩ := x4090 (CertCursor.start p.toSite)
  obtain ⟨b,pb,gb⟩ := x4093 pa
  have layout := restore p.args.room p.args.loaded p.args.target p.delta (by
    have := p.args.high
    have := p.size
    obtain ⟨low,top⟩ := p.args.room
    unfold LocalWrites SpanAt; intros; omega)
  have h : Exiting historyCode s b 0x4097 6 t.external (BitVec.ofNat 64 bs.length) := by
    refine ⟨⟨pb.toSite,(p.cert.join pb.cert).forget,pb.mem,?_,by intros; omega,?_⟩,p.cert.join pb.cert⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,size]
      change (BitVec.ofNat 32 bs.length).setWidth 64 = _
      have := p.size
      have := (dword s 1).isLt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega
  obtain ⟨u,h,cert⟩ := historyRestore layout h p.safe
  have d : Changed s.external u.external (HistoryWrites s bs.length) := h.mem.symm ▸ p.total
  refine ⟨u,⟨?_,d,h.mem.symm ▸ p.bytes,p.size,?_⟩,cert⟩
  · rw [h.mem]; exact h
  · exact fun _ outside => d.keep _ (fun w => p.args.disjoint p.size w outside)

theorem historyEnter (h : Binary.Site historyCode s 0x3fbe)
    (args : HistoryArgs s) (safe : SafeReturn (stackTop s)) :
    ∃ t, Along s t 0x3fcf [] ∧ ∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → gpr t j = gpr s j := by
  have layout := savedLayout args.room args.loaded args.target historyFound
  obtain ⟨a,pa,_⟩ := historySave layout h
  have current : Loaded a.external := pa.mem.symm ▸ (changeSaved args.room 6 (by decide)).live args.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,args.room.sp 7 (by decide)]
  obtain ⟨low,high⟩ := args.room
  obtain ⟨b,w,step⟩ := x3fcb pa.toSite (current.write (.inr (.inl (by omega))))
  have d : Changed (savedMemory s 6) b.external (LocalWrites s 0) := by
    rw [w.mem,pa.mem]
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt LocalWrites; intros; omega)
  have atB : Binary.Site historyCode b 0x3fcc :=
    ⟨w.ready,w.rip,h.wide,(d.live ((changeSaved args.room 6 (by decide)).live args.loaded)).code historyFound⟩
  obtain ⟨t,pt,gt⟩ := x3fcc (CertCursor.start atB)
  have path := pa.cert.join (.cons step pt.cert)
  refine ⟨t,⟨⟨pt.toSite,args,path.forget,pt.mem.symm ▸ d,
    ?_,?_,Resident.nil,Nat.zero_le _⟩,path,safe⟩,?_⟩
  · change gpr t 4 = _
    rw [gt]; exact w.sp.trans ptr
  · rw [gt]
    change gpr b 2 = bump (gpr s 2) 0
    rw [bump_zero,w.keep 2 (by decide),pa.keep 2 (by decide) (by decide)]
  · intro r h3 h4 h5
    rw [gt,setReg,ite_eq_right h3,w.keep r (by simpa using h4),pa.keep r h4 h5]

theorem historyGuard (h : Binary.Site historyCode s 0x3fbe) (args : HistoryArgs s)
    (data : Retained s.external raw a stop chunks) (safe : SafeReturn (stackTop s)) :
    (if raw.length = (dword s 6).toNat ∧ (fragment true chunks).length ≤ (dword s 1).toNat then
      ∃ t, Along s t 0x4015 [] ∧ gpr t 7 = decoded ∧ gpr t 6 = gpr s 7 ∧
        gpr t 2 = BitVec.ofNat 64 raw.length ∧ gpr t 15 = 0
    else ∃ t, HistoryDone s t [] ∧ CertWalk s t) := by
  obtain ⟨b,p,same⟩ := historyEnter h args safe
  have bound := data.bound
  have rawlen : (BitVec.ofNat 32 raw.length).toNat = raw.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨c,hc,gc⟩ := x3fcf (CertCursor.start p.toSite) (p.loaded.read stored_area.1)
  have admitted := p.field (by decide) data.count
  rw [show memLoad b.external 0x1008a7748 32 = _ from admitted] at gc
  obtain ⟨d,hd,gd⟩ := x3fd5 hc
  rw [BitVec.xor_self] at gd
  obtain ⟨e,he,ge,fe⟩ := x3fd8 hd
  obtain ⟨f,hf,gf⟩ := x3fda he
  have n : dword d 2 = BitVec.ofNat 32 raw.length := by
    rw [dword,gd,gc]
    change ((BitVec.ofNat 32 raw.length).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have l : dword d 6 = dword s 6 := by
    rw [dword,gd,gc]
    exact congrArg (BitVec.setWidth 32) (same 6 (by decide) (by decide) (by decide))
  have eq : (dword d 2 = dword d 6) ↔ raw.length = (dword s 6).toNat := by
    rw [n,l,← BitVec.toNat_inj,rawlen]
  have pf := p.later hf (by rw [gf,ge,gd,gc]; rfl) (by rw [gf,ge,gd,gc]; rfl)
  have z : gpr f 15 = 0 := by rw [gf,ge,gd]; rfl
  by_cases len : raw.length = (dword s 6).toNat
  case neg =>
    rw [ite_eq_right (fun h => len h.1)]
    rw [fe,show (dword d 2 == dword d 6) = false from beq_eq_false_iff_ne.mpr
      (fun same => len (eq.mp same))] at pf
    exact pf.finish (by rw [dword,z]; rfl)
  rw [fe,eq.mpr len,beq_self_eq_true] at pf
  obtain ⟨g,hg,gg,fg⟩ := x3fe0 (CertCursor.start pf.toSite)
  obtain ⟨i,hi,gi⟩ := x3fe3 hg
  have dst : gpr f 3 ≠ 0 := by
    rw [pf.output,List.length_nil,bump_zero]
    intro h
    have upper := args.low
    rw [h] at upper
    exact absurd upper (by decide)
  rw [fg,beq_eq_false_iff_ne.mpr dst] at hi
  obtain ⟨j,hj,gj⟩ := x3fe9 hi
  obtain ⟨k,hk,gk,fk⟩ := x3fec hj
  obtain ⟨m,hm,gm⟩ := x3fef hk
  have src : gpr j 7 = gpr s 7 := by
    rw [gj,gi,gg,gf,ge,gd,gc]
    exact same 7 (by decide) (by decide) (by decide)
  rw [fk,src,args.input,show ((0x100fe7db0 : Word) == 0) = false by decide] at hm
  obtain ⟨o,ho,go,fo⟩ := x3ff5 hm
  obtain ⟨q,hq,gq⟩ := x3ff7 ho
  have nz : dword m 2 ≠ 0 := by
    have dn : dword m 2 = dword d 2 := by rw [dword,gm,gk,gj,gi,gg,gf,ge]; rfl
    rw [dn,n,Ne,← BitVec.toNat_inj,rawlen]
    exact Nat.ne_of_gt data.nonempty
  rw [fo,beq_eq_false_iff_ne.mpr nz] at hq
  have pq := pf.later hq (by rw [gq,go,gm,gk,gj,gi,gg]; rfl)
    (by rw [gq,go,gm,gk,gj,gi,gg]; rfl)
  obtain ⟨r,hr,gr,fr⟩ := x3ffd (CertCursor.start pq.toSite) (pq.loaded.read stored_area.2.2)
  obtain ⟨u,hu,gu⟩ := x4003 hr
  have cap : dword q 1 = dword s 1 := by
    rw [dword,gq,go,gm,gk,gj,gi,gg,gf,ge,gd,gc]
    exact congrArg (BitVec.setWidth 32) (same 1 (by decide) (by decide) (by decide))
  have sz : (memLoad q.external 0x100de7774 32).toNat = (fragment true chunks).length := by
    have sig : memLoad q.external 0x100de7774 32 = _ := pq.field (by decide) data.size
    have := data.sizeBound
    rw [sig,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [fr,sz,cap] at hu
  by_cases room : (fragment true chunks).length ≤ (dword s 1).toNat
  · rw [ite_eq_left ⟨len,room⟩]
    rw [decide_eq_true room] at hu
    obtain ⟨v,hv,gv⟩ := x4009 hu
    obtain ⟨w,hw,gw⟩ := x400b hv
    obtain ⟨y,hy,gy⟩ := x4012 hw
    refine ⟨y,pq.later hy (by rw [gy,gw,gv,gu,gr]; rfl) (by rw [gy,gw,gv,gu,gr]; rfl),?_,?_,?_,?_⟩
    · rw [gy,gw]; rfl
    · rw [gy,gw,gv,gu,gr,gq,go,gm,gk,gj,gi,gg,gf,ge,gd,gc]
      exact same 7 (by decide) (by decide) (by decide)
    · have sameLen : dword u 6 = dword d 6 := by rw [dword,gu,gr,gq,go,gm,gk,gj,gi,gg,gf,ge]; rfl
      rw [gy,gw,gv,sameLen,l,len]
      change (dword s 6).setWidth 64 = _
      exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat])
    · rw [gy,gw,gv,gu,gr,gq,go,gm,gk,gj,gi,gg]; exact z
  · rw [ite_eq_right (fun h => room h.2)]
    rw [decide_eq_false room] at hu
    apply (pq.later hu (by rw [gu,gr]) (by rw [gu,gr])).finish
    rw [dword,gu,gr,gq,go,gm,gk,gj,gi,gg]
    exact congrArg (BitVec.setWidth 32) z

theorem historyCompare (p : Along s t 0x4015 [])
    (data : Retained s.external raw a stop chunks)
    (input : Resident s.external (gpr s 7) buf)
    (len : raw.length = buf.length)
    (left : gpr t 7 = decoded) (right : gpr t 6 = gpr s 7)
    (count : gpr t 2 = BitVec.ofNat 64 raw.length) (zero : gpr t 15 = 0) :
    (if raw = buf then ∃ u, Along s u 0x401e [] else ∃ u, HistoryDone s u [] ∧ CertWalk s u) := by
  obtain ⟨b,w,step⟩ := x4015 p.toSite p.pushRoom
  have c := p.toAtHistory.called w
  have layout := libLayout c.room c.loaded
    (by rw [c.target]; exact Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.memcmpFound
  have bound := data.bound
  have rd : ∀ u : X86.State σ, u.external = libSpill b →
      ByteSource u (gpr b 7) raw ∧ ByteSource u (gpr b 6) buf := by
    intro u eq
    rw [w.keep 7 (by decide),left,w.keep 6 (by decide),right,p.args.input]
    have ok : Loaded u.external := eq.symm ▸ c.delta.live p.loaded
    have dd : decoded.toNat = 0x1009e7770 := rfl
    have rr : (0x100fe7db0 : Word).toNat = 0x100fe7db0 := rfl
    rw [p.args.input] at input
    exact ⟨ok.bytes (eq.symm ▸ c.source p.toAtHistory data.copy (by omega) (by omega))
      (.inr (.inr (.inl (by omega)))),
      ok.bytes (eq.symm ▸ c.source p.toAtHistory input (by omega) (by omega)) (.inl (by omega))⟩
  obtain ⟨u,r,ret,cert,eq⟩ := certMemcmpRet (s := b) (by rw [c.target]; decide)
    ⟨w.ready,w.rip,p.wide,c.loaded.code Ulib.memcmpFound⟩
    layout rd ((w.keep 2 (by decide)).trans count) (by omega) len
  have changed : Changed (savedMemory s 6) u.external (LocalWrites s 0) :=
    ret.mem.symm ▸ p.delta.trans c.delta
  have live : Loaded u.external := ret.mem.symm ▸ c.delta.live p.loaded
  have path := p.cert.join (.cons step (DecoderScope.ofLow ret.path cert))
  have k : Along s u 0x401a [] :=
    ⟨⟨⟨ret.ready,ret.rip.trans c.target,p.wide,live.code historyFound⟩,p.args,
      path.forget,changed,
      (ret.sp.trans c.stack).trans p.sp,
      (ret.saved 3 (by decide)).trans ((w.keep 3 (by decide)).trans p.output),
      Resident.nil,Nat.zero_le _⟩,path,p.safe⟩
  obtain ⟨v,hv,gv,fv⟩ := x401a (CertCursor.start k.toSite)
  obtain ⟨y,hy,gy⟩ := x401c hv
  have val : dword u 0 = r := by
    rw [dword,ret.value,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  rw [fv,val] at hy
  split
  · next same =>
    rw [eq.mpr same,beq_self_eq_true] at hy
    exact ⟨y,k.later hy (by rw [gy,gv]) (by rw [gy,gv])⟩
  · next diff =>
    rw [beq_eq_false_iff_ne.mpr (fun h => diff (eq.mp h))] at hy
    apply (k.later hy (by rw [gy,gv]) (by rw [gy,gv])).finish
    rw [dword,gy,gv,ret.saved 15 (by decide),w.keep 15 (by decide),zero]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.History
