import Harness.Proofs.ServiceDecodeHistoryState
import Harness.Proofs.ServiceElfUlib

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

variable [Separate σ] [StackModel σ]

theorem historyGuard (h : Binary.Site historyCode s 0x3fbe) (args : HistoryArgs s)
    (data : Retained s.external raw a stop chunks) :
    (if raw.length = (dword s 6).toNat ∧ (fragment true chunks).length ≤ (dword s 1).toNat then
      ∃ t, AtHistory s t 0x4015 [] ∧ gpr t 7 = decoded ∧ gpr t 6 = gpr s 7 ∧
        gpr t 2 = BitVec.ofNat 64 raw.length ∧ gpr t 15 = 0
    else ∃ t, HistoryDone s t []) := by
  obtain ⟨b,p,same⟩ := historyEnter h args
  have bound := data.bound
  have rawlen : (BitVec.ofNat 32 raw.length).toNat = raw.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨c,hc,gc⟩ := x3fcf p.toSite.start (p.loaded.read stored_area.1)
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
  obtain ⟨g,hg,gg,fg⟩ := x3fe0 pf.toSite.start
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
  obtain ⟨r,hr,gr,fr⟩ := x3ffd pq.toSite.start (pq.loaded.read stored_area.2.2)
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

omit [StackModel σ] in
theorem AtHistory.pushRoom (p : AtHistory s t pc bs) :
    DataWritable t (pushAddr t) 8 := by
  have fr := p.frame
  obtain ⟨low,top⟩ := p.args.room
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have live := p.delta.live
  have saved : Loaded (savedMemory s 6) := by
    exact (changeSaved p.args.room 6 (by decide)).live p.args.loaded
  exact (live saved).write (.inr (.inl (by omega)))

structure Called (s t a : X86.State σ) (ret : Nat) (bs : Bytes) : Prop where
  loaded : Loaded a.external
  room : Room a
  target : stackTop a = pcAt ret
  stack : stackPtr a + 8 = stackPtr t
  delta : Changed t.external (libSpill a) (LocalWrites s 0)
  old : Changed s.external (libSpill a) (HistoryWrites s bs.length)

omit [StackModel σ] in
theorem AtHistory.called (p : AtHistory s t pc bs) (w : Pushed t u i (pcAt j)) :
    Called s t u j bs := by
  obtain ⟨low,top⟩ := p.args.room
  have fr := p.frame
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have sp := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have d : Changed t.external (libSpill u) (LocalWrites s 0) := by
    have := room.push
    exact (init.widen (by unfold LocalWrites SpanAt; intros; omega)).trans
      ((spill room).widen (by unfold LocalWrites SpanAt; intros; omega))
  refine ⟨init.live p.loaded,room,?_,?_,d,p.total.trans (d.widen ?_)⟩
  · change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  · rw [w.sp,pushAddr,BitVec.sub_add_cancel]
  · unfold LocalWrites HistoryWrites Spills SpanAt
    intros; omega

omit [StackModel σ] [Separate σ] in
theorem Called.source {addr : Word} (c : Called s t u i bs) (p : AtHistory s t pc bs)
    (h : Resident s.external addr xs)
    (lower : 0x1009e7770 ≤ addr.toNat) (upper : addr.toNat+xs.length ≤ 0x1013e7db0) :
    Resident (libSpill u) addr xs := by
  have := p.size
  have := p.args.high
  obtain ⟨low,top⟩ := p.args.room
  exact c.old.bytes h (by omega) (by unfold HistoryWrites Spills SpanAt; intros; omega)

theorem historyCompare (p : AtHistory s t 0x4015 [])
    (data : Retained s.external raw a stop chunks)
    (input : Resident s.external (gpr s 7) buf)
    (len : raw.length = buf.length)
    (left : gpr t 7 = decoded) (right : gpr t 6 = gpr s 7)
    (count : gpr t 2 = BitVec.ofNat 64 raw.length) (zero : gpr t 15 = 0) :
    (if raw = buf then ∃ u, AtHistory s u 0x401e [] else ∃ u, HistoryDone s u []) := by
  obtain ⟨b,w⟩ := x4015 p.toSite p.pushRoom
  have c := p.called w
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
    exact ⟨ok.bytes (eq.symm ▸ c.source p data.copy (by omega) (by omega))
      (.inr (.inr (.inl (by omega)))),
      ok.bytes (eq.symm ▸ c.source p input (by omega) (by omega)) (.inl (by omega))⟩
  obtain ⟨u,r,ret,eq⟩ := Ulib.memcmp_ret ⟨w.ready,w.rip,p.wide,c.loaded.code Ulib.memcmpFound⟩
    layout rd ((w.keep 2 (by decide)).trans count) (by omega) len
  have changed : Changed (savedMemory s 6) u.external (LocalWrites s 0) :=
    ret.mem.symm ▸ p.delta.trans c.delta
  have live : Loaded u.external := ret.mem.symm ▸ c.delta.live p.loaded
  have k : AtHistory s u 0x401a [] :=
    ⟨⟨ret.ready,ret.rip.trans c.target,p.wide,live.code historyFound⟩,p.args,
      (p.path.join (walk_one w.step)).join ret.path.path,changed,
      (ret.sp.trans c.stack).trans p.sp,
      (ret.saved 3 (by decide)).trans ((w.keep 3 (by decide)).trans p.output),
      Resident.nil,Nat.zero_le _⟩
  obtain ⟨v,hv,gv,fv⟩ := x401a k.toSite.start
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

end JobChannel.HTTPS.Agent.ServiceElf.Decode
