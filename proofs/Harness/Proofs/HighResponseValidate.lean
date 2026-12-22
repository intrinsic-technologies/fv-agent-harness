import Harness.Proofs.HighResponseStartOps
import Harness.Proofs.HighResponseUtf

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

structure Started (s t : X86.State σ) (pc : Nat) : Prop extends toChecked : InReply s t pc 0 where
  reset : Cleared t.external
  zero : gpr t 15 = 0
  input : gpr t 7 = rawBase
  model : gpr t 2 = modelBase
  out : gpr t 1 = batchBase

variable [Separate σ] [StackModel σ]

theorem resetReply (safe : SafeReturn (stackTop s)) (h : Binary.Site entryCode s 0x3040) (args : ReplyArgs s) :
    ∃ t, Started s t 0x3067 ∧ gpr t 3 = (dword s 6).setWidth 64 := by
  obtain ⟨a,pa,bp⟩ := entrySave (savedLayout args.room args.loaded args.target entryFound) h
  obtain ⟨b,hb,gb⟩ := x304d (CertCursor.start pa.toSite)
  obtain ⟨c,hc,gc⟩ := x3054 hb
  obtain ⟨d,hd,gd⟩ := x3056 hc
  rw [BitVec.xor_self] at gd
  have count : dword b 6 = dword s 6 := by
    rw [dword,gb]; exact congrArg (BitVec.setWidth 32) (pa.keep 6 (by decide) (by decide))
  rw [count] at gc
  have len : gpr d 3 = (dword s 6).setWidth 64 := by rw [gd,gc]; rfl
  have pd : InReply s d 0x3059 0 := by
    refine ⟨⟨hd.ready,hd.rip,h.wide,(pa.cert.join hd.cert).forget,args,?_,?_,?_,?_,by decide⟩,
      safe,pa.cert.join hd.cert⟩
    · rw [hd.mem,pa.mem]; exact Changed.refl
    · rw [gd,gc,gb]; exact bp
    · change gpr d 4 = _
      rw [gd,gc,gb]
      change stackPtr a - 0x1b8 = _
      rw [pa.sp]; rfl
    · rw [dword,len,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  obtain ⟨e,we⟩ := x3059 (pd.site entryFound) (pd.loaded.write (.inr (.inr (.inl (by decide)))))
  obtain ⟨pe,_,id⟩ := pd.fieldStore we (by decide)
  obtain ⟨u,wu⟩ := x3060 (pe.site entryFound) (pe.loaded.write stored_area.1)
  obtain ⟨pu,du,ad⟩ := pe.fieldStore wu (by decide)
  have zero : gpr d 15 = 0 := by rw [gd]; rfl
  have reset : Cleared u.external := by
    constructor
    · change memLoad u.external 0x1008a7744 32 = _
      rw [du.load _ _ (by decide) (by unfold SpanAt; change ∀ j, 0x1008a7744 ≤ j →
        j < 0x1008a7744 + 32/8 → ¬ (0x1008a7748 ≤ j ∧ j < 0x1008a7748+4); intros; omega),
        id,dword,zero]; rfl
    · rw [dword,we.regs,zero] at ad; exact ad
  refine ⟨u,⟨pu,reset,?_,?_,?_,?_⟩,?_⟩
  · rw [wu.regs,we.regs,zero]
  · rw [wu.regs,we.regs,gd,gc,gb]; exact (pa.keep 7 (by decide) (by decide)).trans args.input
  · rw [wu.regs,we.regs,gd,gc,gb]; exact (pa.keep 2 (by decide) (by decide)).trans args.model
  · rw [wu.regs,we.regs,gd,gc,gb]; exact (pa.keep 1 (by decide) (by decide)).trans args.out
  · rw [wu.regs,we.regs,len]

theorem startReply (exit : HighEpilogue) (safe : SafeReturn (stackTop s))
    (h : Binary.Site entryCode s 0x3040) (args : ReplyArgs s) :
    (if 0 < (dword s 6).toNat ∧ (dword s 6).toNat ≤ 4194304 then
      ∃ t, Started s t 0x3096 ∧ gpr t 14 = rawBase ∧ gpr t 13 = modelBase ∧
        gpr t 3 = (dword s 6).setWidth 64
    else ∃ t, ReplyDone s t [] ∧ Cleared t.external ∧ CertWalk s t) := by
  obtain ⟨t,p,len⟩ := resetReply safe h args
  obtain ⟨b,hb,gb⟩ := x3067 (CertCursor.start (p.site entryFound))
  rw [len] at gb
  obtain ⟨c,hc,gc,fc⟩ := x306a hb
  obtain ⟨d,hd,gd⟩ := x306f hc
  have cond : (dword b 0).toNat ≤ (0x3fffff : BitVec 32).toNat ↔
      0 < (dword s 6).toNat ∧ (dword s 6).toNat ≤ 4194304 := by
    rw [dword,gb]; exact lengthTest _
  rw [fc] at hd
  have pd := p.toChecked.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
    (by rw [gd,gc,gb]; rfl)
  have now : Started s d (if !decide ((dword b 0).toNat ≤ ((0x3fffff : BitVec 32)).toNat) then 0x3fa9 else 0x3075) := by
    refine ⟨pd,hd.mem.symm ▸ p.reset,?_,?_,?_,?_⟩
    · rw [gd,gc,gb]; exact p.zero
    · rw [gd,gc,gb]; exact p.input
    · rw [gd,gc,gb]; exact p.model
    · rw [gd,gc,gb]; exact p.out
  split
  · next fit =>
    rw [decide_eq_true (cond.mpr fit)] at now
    obtain ⟨e,he,ge⟩ := x3075 (CertCursor.start (now.site entryFound))
    obtain ⟨f,hf,gf,ff⟩ := x3078 he
    obtain ⟨g,hg,gg⟩ := x307b hf
    have src : gpr e 7 = rawBase := by rw [ge]; exact now.input
    rw [ff,src,show (rawBase == 0) = false by decide] at hg
    obtain ⟨k,hk,gk⟩ := x3081 hg
    obtain ⟨m,hm,gm,fm⟩ := x3084 hk
    obtain ⟨n,hn,gn⟩ := x3087 hm
    have model : gpr k 2 = modelBase := by rw [gk,gg,gf,ge]; exact now.model
    rw [fm,model,show (modelBase == 0) = false by decide] at hn
    obtain ⟨r,hr,gr,fr⟩ := x308d hn
    obtain ⟨u,hu,gu⟩ := x3090 hr
    have dst : gpr n 1 = batchBase := by rw [gn,gm,gk,gg,gf,ge]; exact now.out
    rw [fr,dst,show (batchBase == 0) = false by decide] at hu
    have pu := now.toChecked.later hu (by rw [gu,gr,gn,gm,gk,gg,gf,ge]; rfl)
      (by rw [gu,gr,gn,gm,gk,gg,gf,ge]; rfl) (by rw [gu,gr,gn,gm,gk,gg,gf,ge]; rfl)
    refine ⟨u,⟨pu,hu.mem.symm ▸ now.reset,?_,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [gu,gr,gn,gm,gk,gg,gf,ge]; exact now.zero
    · rw [gu,gr,gn,gm,gk,gg,gf]; exact src
    · rw [gu,gr,gn,gm]; exact model
    · rw [gu,gr,dst]
    · rw [gu,gr,gn,gm,gk,gg,gf,ge]; exact now.input
    · rw [gu,gr,gn,gm,gk,gg,gf,ge]; exact now.model
    · rw [gu,gr,gn,gm,gk,gg,gf,ge,gd,gc,gb]; exact len
  · next invalid =>
    rw [decide_eq_false (fun ok => invalid (cond.mp ok))] at now
    obtain ⟨u,ret,mem,cert⟩ := now.toChecked.done (bs := []) (by rw [dword,now.zero]; rfl) Resident.nil exit
    exact ⟨u,ret,mem.symm ▸ now.reset,cert⟩

theorem checkInput (exit : HighEpilogue) (p : Started s t 0x3096)
    (base : gpr t 14 = rawBase) (model : gpr t 13 = modelBase)
    (src : Resident s.external rawBase raw) (len : dword s 6 = BitVec.ofNat 32 raw.length)
    (pos : 0 < raw.length) (le : raw.length ≤ 4194304) :
    if text raw then ∃ u, DocumentStart s u raw ∧ CertWalk s u else ∃ u, ReplyDone s u [] ∧ Cleared u.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := Validation.at3096 (CertCursor.start (p.site Utf.found))
  rw [p.len,len,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := Validation.at3099 ha
  obtain ⟨c,hc,gc⟩ := Validation.at309e hb
  rw [BitVec.xor_self] at gc
  obtain ⟨d,hd,gd⟩ := Validation.at30a1 hc
  obtain ⟨e,he,ge⟩ := Validation.at30a4 hd
  have n : dword d 3 = BitVec.ofNat 32 raw.length := by
    rw [dword,gd,gc,gb,ga]; exact p.len.trans len
  rw [n] at ge
  have pe := p.toChecked.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl)
  have ptr : gpr e 6 = rawBase := by rw [ge,gd,gc,gb,ga]; exact base
  have scan : Utf.Scan e raw := ⟨by rw [dword,ge]; exact low32 _,by omega,
    by rw [ptr]; exact pe.toInReply.rawBytes src le⟩
  obtain ⟨u,hu,fixed⟩ := Validation.loop he.toSite scan (List.length_pos_iff.mp pos)
    (by rw [ge,gd,gc,gb]; rfl)
  have pu := pe.later hu (fixed 5 (by decide)) (fixed 4 (by decide)) (fixed 3 (by decide))
  have reset : Cleared u.external := (hu.mem.trans he.mem).symm ▸ p.reset
  have zero : gpr u 15 = 0 := by rw [fixed 15 (by decide),ge,gd,gc]; rfl
  split
  · next valid =>
    rw [ite_eq_left valid] at pu
    refine ⟨u,⟨pu.toInReply,⟨src,len,pos,le,valid⟩,reset,zero,?_,?_,?_,?_⟩,pu.cert⟩
    · rw [fixed 14 (by decide),ge,gd,gc,gb,ga]; exact base
    · rw [fixed 13 (by decide),ge,gd,gc,gb,ga]; exact model
    · rw [fixed 1 (by decide),ge,gd,gc,gb,ga]; exact p.out
    · rw [fixed 11 (by decide),ge,gd,gc,gb,ga]; rfl
  · next invalid =>
    rw [ite_eq_right invalid] at pu
    obtain ⟨v,ret,eq,cert⟩ := pu.done (bs := []) (by rw [dword,zero]; rfl) Resident.nil exit
    exact ⟨v,ret,eq.symm ▸ reset,cert⟩

end

theorem highValidate (exit : HighEpilogue) : HighValidate := by
  intro σ _ _ _ _ _ _ _ _ s raw site args src len safe
  have run := startReply exit safe site args
  rw [← len] at run
  split at run
  · next size =>
    obtain ⟨t,p,base,model,_⟩ := run
    have eq : dword s 6 = BitVec.ofNat 32 raw.length := by rw [len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have out := checkInput exit p base model src eq size.1 size.2
    simp only [show fits 4194304 raw.length from size,true_and]
    exact out
  · next bad => rw [ite_eq_right (fun ok => bad ok.1)]; exact run

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
