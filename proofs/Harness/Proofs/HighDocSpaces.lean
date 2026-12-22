import Harness.Proofs.HighDocSpaceOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

open Doc
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

variable [Separate σ] [StackModel σ]

theorem skipInit (ro : Constants s.external) (p : Decode.InReply s t 0x31a8 0)
    (r : Doc.Scan s t j (b::xs)) (walk : CertWalk s t) :
    ∃ u, Skipped s t u 0x31cd j (b::xs) 2 6 ∧ CertWalk s u := by
  induction xs generalizing b j t with
  | nil =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x31a8 (CertCursor.start (p.site docInitFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x31ab ha
    have addr : gpr c 2 + (gpr c 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x31b2 hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x31b6 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x31b8 (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x31b8 (CertCursor.start (pe.site docInitFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x31bb (pf.site docInitFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x31bf (CertCursor.start (pg.site docInitFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x31c2 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [rg.eq,beq_self_eq_true] at pl
      have sk := skip_cons (j := j) (xs := []) sp
      obtain ⟨o,ho,go⟩ := DocSteps.x31c4 (CertCursor.start (pl.site docInitFound))
      obtain ⟨q,hq,gq⟩ := DocSteps.x31c7 ho
      have pq := pl.later hq.toCursor (by rw [gq,go]; rfl) (by rw [gq,go]; rfl) (by rw [gq,go]; rfl)
      have rq := rl.move hq.mem (by rw [gq,go,← rl.eq]; rfl) (by rw [gq,go]; rfl)
      exact ⟨q,⟨⟨pq.toInReply,by rw [hq.mem]; exact delta⟩,by rw [sk.1,sk.2]; exact rq,
        fun i hi ha hb => by rw [gq,go,setReg,ite_eq_right hi]; exact stable i hi ha hb⟩,wl.join hq.cert⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := []) sp
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩
  | cons b2 xs ih =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x31a8 (CertCursor.start (p.site docInitFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x31ab ha
    have addr : gpr c 2 + (gpr c 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x31b2 hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x31b6 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x31b8 (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x31b8 (CertCursor.start (pe.site docInitFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x31bb (pf.site docInitFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x31bf (CertCursor.start (pg.site docInitFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x31c2 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [beq_eq_false_iff_ne.mpr rg.neq] at pl
      obtain ⟨u,pu,wu⟩ := ih pl.toInReply rl wl
      exact ⟨u,pu.skipOne delta stable sp,wu⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := (b2::xs)) sp
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩

theorem skipMember (ro : Constants s.external) (p : Decode.InReply s t 0x3304 0)
    (r : Doc.Scan s t j (b::xs)) (walk : CertWalk s t) :
    ∃ u, Skipped s t u 0x3335 j (b::xs) 2 6 ∧ CertWalk s u := by
  induction xs generalizing b j t with
  | nil =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x3304 (CertCursor.start (p.site memberFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x3307 ha
    have addr : gpr c 2 + (gpr c 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x330e hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3312 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x3314 (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x3314 (CertCursor.start (pe.site memberFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x3317 (pf.site memberFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x331b (CertCursor.start (pg.site memberFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x331e hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [rg.eq,beq_self_eq_true] at pl
      have sk := skip_cons (j := j) (xs := []) sp
      obtain ⟨o,ho,go⟩ := DocSteps.x3320 (CertCursor.start (pl.site memberFound))
      obtain ⟨q,hq,gq⟩ := DocSteps.x3323 ho
      have pq := pl.later hq.toCursor (by rw [gq,go]; rfl) (by rw [gq,go]; rfl) (by rw [gq,go]; rfl)
      have rq := rl.move hq.mem (by rw [gq,go,← rl.eq]; rfl) (by rw [gq,go]; rfl)
      exact ⟨q,⟨⟨pq.toInReply,by rw [hq.mem]; exact delta⟩,by rw [sk.1,sk.2]; exact rq,
        fun i hi ha hb => by rw [gq,go,setReg,ite_eq_right hi]; exact stable i hi ha hb⟩,wl.join hq.cert⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := []) sp
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩
  | cons b2 xs ih =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x3304 (CertCursor.start (p.site memberFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x3307 ha
    have addr : gpr c 2 + (gpr c 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x330e hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3312 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x3314 (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x3314 (CertCursor.start (pe.site memberFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x3317 (pf.site memberFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x331b (CertCursor.start (pg.site memberFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x331e hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [beq_eq_false_iff_ne.mpr rg.neq] at pl
      obtain ⟨u,pu,wu⟩ := ih pl.toInReply rl wl
      exact ⟨u,pu.skipOne delta stable sp,wu⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := (b2::xs)) sp
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩

omit [StackModel σ] in
theorem skipAtom (ro : Constants s.external) (p : Decode.InReply s t 0x360b 0)
    (r : Doc.Scan s t j (b::xs)) (walk : CertWalk s t) :
    ∃ u, Skipped s t u 0x362a j (b::xs) 2 6 ∧ CertWalk s u := by
  induction xs generalizing b j t with
  | nil =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x360b (CertCursor.start (p.site reduceFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x360e ha
    have addr : gpr c 2 + (gpr c 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x3615 hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3619 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x361b (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x361b (CertCursor.start (pe.site reduceFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x361e (pf.site reduceFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x3622 (CertCursor.start (pg.site reduceFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x3625 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [rg.eq,beq_self_eq_true] at pl
      have sk := skip_cons (j := j) (xs := []) sp
      obtain ⟨o,ho,go⟩ := DocSteps.x3627 (CertCursor.start (pl.site reduceFound))
      have po := pl.later ho.toCursor (by rw [go]; rfl) (by rw [go]; rfl) (by rw [go]; rfl)
      have rq := rl.move ho.mem (by rw [go,← rl.eq]; rfl) (by rw [go]; rfl)
      exact ⟨o,⟨⟨po.toInReply,by rw [ho.mem]; exact delta⟩,by rw [sk.1,sk.2]; exact rq,
        fun i hi ha hb => by rw [go,setReg,ite_eq_right hi]; exact stable i hi ha hb⟩,wl.join ho.cert⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := []) sp
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩
  | cons b2 xs ih =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x360b (CertCursor.start (p.site reduceFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x360e ha
    have addr : gpr c 2 + (gpr c 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x3615 hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3619 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x361b (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x361b (CertCursor.start (pe.site reduceFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x361e (pf.site reduceFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x3622 (CertCursor.start (pg.site reduceFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x3625 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [beq_eq_false_iff_ne.mpr rg.neq] at pl
      obtain ⟨u,pu,wu⟩ := ih pl.toInReply rl wl
      exact ⟨u,pu.skipOne delta stable sp,wu⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := (b2::xs)) sp
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩

omit [StackModel σ] in
theorem skipClose (ro : Constants s.external) (p : Decode.InReply s t 0x3686 0)
    (r : Doc.Scan s t j (b::xs)) (walk : CertWalk s t) :
    ∃ u, Skipped s t u (if ws (b::xs) = [] then 0x36a2 else 0x36a7) j (b::xs) 6 7 ∧ CertWalk s u := by
  induction xs generalizing b j t with
  | nil =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x3686 (CertCursor.start (p.site reduceFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x3689 ha
    have addr : gpr c 6 + (gpr c 7 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x3690 hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3694 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 6 7 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x3696 (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x3696 (CertCursor.start (pe.site reduceFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x3699 (pf.site reduceFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x369d (CertCursor.start (pg.site reduceFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x36a0 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 6 7 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [rg.eq,beq_self_eq_true] at pl
      have sk := skip_cons (j := j) (xs := []) sp
      rw [sk.2,ite_eq_left (show ws [] = [] from rfl)]
      exact ⟨l,⟨⟨pl.toInReply,delta⟩,by rw [sk.1,sk.2]; exact rl,stable⟩,wl⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := []) sp
      rw [sk.2,ite_eq_right (by simp)]
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩
  | cons b2 xs ih =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x3686 (CertCursor.start (p.site reduceFound)) (r.rd p)
    rw [r.byte] at ga
    obtain ⟨c,hc,gc⟩ := DocSteps.x3689 ha
    have addr : gpr c 6 + (gpr c 7 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [gc,ga]; exact spaceAddr b
    have rc : Constants c.external := hc.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x3690 hc (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3694 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 6 7 := by
      intro l h0 ha hb
      simp only [ge,gd,gc,ga,setReg,ite_eq_right ha,ite_eq_right hb]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x3696 (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x3696 (CertCursor.start (pe.site reduceFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x3699 (pf.site reduceFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x369d (CertCursor.start (pg.site reduceFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x36a0 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 6 7 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [beq_eq_false_iff_ne.mpr rg.neq] at pl
      obtain ⟨u,pu,wu⟩ := ih pl.toInReply rl wl
      rw [(skip_cons (j := j) (xs := b2::xs) sp).2]
      exact ⟨u,pu.skipOne delta stable sp,wu⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := (b2::xs)) sp
      rw [sk.2,ite_eq_right (by simp)]
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩

omit [StackModel σ] in
theorem skipDone (ro : Constants s.external) (p : Decode.InReply s t 0x3761 0)
    (r : Doc.Scan s t j (b::xs)) (table : gpr t 6 = 0x1000291f0) (walk : CertWalk s t) :
    ∃ u, Skipped s t u (if ws (b::xs) = [] then 0x3776 else 0x3778) j (b::xs) 2 6 ∧ CertWalk s u := by
  induction xs generalizing b j t with
  | nil =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x3761 (CertCursor.start (p.site reduceFound)) (r.rd p)
    rw [r.byte] at ga
    have addr : gpr a 2 + (gpr a 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [ga,← spaceAddr]; change _ + (gpr t 6 <<< (0 : Nat)) + _ = _; rw [table]; rfl
    have rc : Constants a.external := ha.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x3764 ha (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3768 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,ga,setReg,ite_eq_right ha]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,ga]; rfl) (by rw [ge,gd,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x376a (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x376a (CertCursor.start (pe.site reduceFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x376d (pf.site reduceFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x3771 (CertCursor.start (pg.site reduceFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x3774 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [rg.eq,beq_self_eq_true] at pl
      have sk := skip_cons (j := j) (xs := []) sp
      rw [sk.2,ite_eq_left (show ws [] = [] from rfl)]
      exact ⟨l,⟨⟨pl.toInReply,delta⟩,by rw [sk.1,sk.2]; exact rl,stable⟩,wl⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := []) sp
      rw [sk.2,ite_eq_right (by simp)]
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩
  | cons b2 xs ih =>
    obtain ⟨a,ha,ga⟩ := DocSteps.x3761 (CertCursor.start (p.site reduceFound)) (r.rd p)
    rw [r.byte] at ga
    have addr : gpr a 2 + (gpr a 6 <<< (0 : Nat)) + 0 = spaceAt b := by
      rw [ga,← spaceAddr]; change _ + (gpr t 6 <<< (0 : Nat)) + _ = _; rw [table]; rfl
    have rc : Constants a.external := ha.mem.symm ▸ p.constants ro
    obtain ⟨d,hd,gd,fd⟩ := DocSteps.x3764 ha (by rw [addr]; exact spaceRd rc b)
    obtain ⟨e,he,ge⟩ := DocSteps.x3768 hd
    rw [fd,addr,spaceTest rc] at he
    have fixed : Doc.Stable t e 2 6 := by
      intro l h0 ha hb
      simp only [ge,gd,ga,setReg,ite_eq_right ha]
    have pe := (Doc.Track.init p (Moved s)).later he.toCursor
      (fixed 5 (by decide) (by decide) (by decide))
      (fixed 4 (by decide) (by decide) (by decide))
      (fixed 3 (by decide) (by decide) (by decide))
    have re := r.move he.mem (by rw [ge,gd,ga]; rfl) (by rw [ge,gd,ga]; rfl)
    by_cases sp : whitespace b = true
    · rw [sp] at pe
      change Doc.Track s e t.external 0x376a (Moved s) at pe
      obtain ⟨f,hf,gf⟩ := DocSteps.x376a (CertCursor.start (pe.site reduceFound))
      have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
      obtain ⟨g,w⟩ := DocSteps.x376d (pf.site reduceFound)
        (pf.wr (pf.address 88) (by decide) (by decide))
      obtain ⟨pg,rg,fg⟩ := consume pe.toInReply re hf.toCursor (by rw [gf]; rfl)
        (by intro i ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      obtain ⟨h,hh,gh,fh⟩ := DocSteps.x3771 (CertCursor.start (pg.site reduceFound))
      obtain ⟨l,hl,gl⟩ := DocSteps.x3774 hh
      rw [fh] at hl
      have pl := pg.later hl.toCursor (by rw [gl,gh]) (by rw [gl,gh]) (by rw [gl,gh])
      have wl := (((walk.join he.cert).join hf.cert).join (.one w.cert)).join hl.cert
      have rl := rg.move hl.mem (by rw [gl,gh]) (by rw [gl,gh])
      have delta := pg.diff
      rw [he.mem] at delta
      rw [← hl.mem] at delta
      have stable : Doc.Stable t l 2 6 := by
        intro k hk hk1 hk2
        rw [gl,gh,fg k hk,fixed k hk hk1 hk2]
      rw [beq_eq_false_iff_ne.mpr rg.neq] at pl
      obtain ⟨u,pu,wu⟩ := ih pl.toInReply rl (by rw [gl,gh,fg 6 (by decide),ge,gd,ga]; exact table) wl
      rw [(skip_cons (j := j) (xs := b2::xs) sp).2]
      exact ⟨u,pu.skipOne delta stable sp,wu⟩
    · rw [Bool.eq_false_iff.mpr sp] at pe
      have sk := skip_stop (j := j) (xs := (b2::xs)) sp
      rw [sk.2,ite_eq_right (by simp)]
      exact ⟨e,⟨pe,by rw [sk.1,sk.2]; exact re,fixed⟩,walk.join he.cert⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
