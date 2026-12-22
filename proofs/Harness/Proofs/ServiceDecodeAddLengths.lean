import Harness.Proofs.ServiceDecodeAddGuard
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

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {num size tag id data : Nat}

variable [Separate σ] [StackModel σ]

omit [StackModel σ] [Separate σ] in
theorem AddAt.later (p : AddAt s t ancestor i tag id data) (q : Cursor stageCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4)
    (batch : gpr u 3 = gpr t 3) (id' : gpr u 15 = gpr t 15) (data' : gpr u 14 = gpr t 14) :
    AddAt s u ancestor j tag id data :=
  ⟨p.toCallee.later q bp sp,batch.trans p.batch,q.mem.symm ▸ p.saved,
    (congrArg (BitVec.setWidth 32) id').trans p.ident,
    (congrArg (BitVec.setWidth 32) data').trans p.payload⟩

theorem AddAt.strlen (p : AddAt s t ancestor i tag id data) (w : Pushed t u 0xc8 (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ) (input : CText t.external (gpr t 7) bs) :
    ∃ v, AddAt s v ancestor j tag id data ∧ gpr v 0 = BitVec.ofNat 64 bs.length ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨v,q,ch,len,keep⟩ := p.toCallee.strlen w target input
  have := p.args.tagNat
  have := p.args.room.1
  have := p.args.room.2
  exact ⟨v,⟨q,(keep 3 (by decide)).trans p.batch,
      (ch.load _ _ (by omega) (by unfold ChildSlots; intros; omega)).trans p.saved,
      by rw [dword,keep 15 (by decide)]; exact p.ident,
      by rw [dword,keep 14 (by decide)]; exact p.payload⟩,len,keep⟩

theorem addPayloadLength (p : AddAt s t ancestor 0x48dc tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (src : dword t 1 = BitVec.ofNat 32 data) :
    ∃ u, AddAt s u ancestor 0x48fc tag id data ∧
      gpr u 0 = BitVec.ofNat 64 ys.length ∧ gpr u 13 = decoded := by
  have := h.payload.small
  obtain ⟨a,ha,ga⟩ := x48dc (p.site stageFound).start
  rw [src,u32_widen (by omega)] at ga
  have val : gpr a 0 = BitVec.ofNat 64 data := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := x48de ha
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  obtain ⟨c,hc,gc⟩ := x48e2 hb
  have pc := p.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ea : gpr c 1 + (gpr c 0 <<< (2 : Nat)) + 0xc = cell data 12 := by rw [gc,gb]; rfl
  obtain ⟨l,hl,field,text⟩ := (h.tempString pc.toCallee h.payload).source
  obtain ⟨d,hd,gd⟩ := x48e9 (pc.site stageFound).start (pc.loaded.read (ea.symm ▸ cell_area h.payload.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x48ed hd
  obtain ⟨f,hf,gf⟩ := x48f4 he
  have addr : gpr e 7 + gpr e 13 = bump decoded l := by rw [BitVec.add_comm,ge,gd]; rfl
  rw [addr] at gf
  have pf := pc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  obtain ⟨g,w⟩ := x48f7 (pf.site stageFound) pf.pushRoom
  obtain ⟨u,q,len,keep⟩ := pf.strlen (bs := ys) w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [hf.mem,gf]; exact text)
  exact ⟨u,q,len,by rw [keep 13 (by decide),gf,ge]; rfl⟩

theorem addIdLength (p : AddAt s t ancestor 0x490c tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (str : StringRow s.external id xs)
    (ptr : gpr t 13 = decoded) (count : gpr t 9 = BitVec.ofNat 64 ys.length)
    (zero : gpr t 12 = 0) :
    ∃ u, AddAt s u ancestor 0x492f tag id data ∧
      gpr u 0 = BitVec.ofNat 64 xs.length ∧ gpr u 9 = BitVec.ofNat 64 ys.length ∧ gpr u 12 = 0 := by
  have := str.small
  obtain ⟨a,ha,ga⟩ := x490c (p.site stageFound).start
  rw [p.ident,u32_widen (by omega)] at ga
  have val : gpr a 0 = BitVec.ofNat 64 id := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := x490f ha
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  obtain ⟨c,hc,gc⟩ := x4913 hb
  have pc := p.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ea : gpr c 1 + (gpr c 0 <<< (2 : Nat)) + 0xc = cell id 12 := by rw [gc,gb]; rfl
  obtain ⟨l,hl,field,text⟩ := (h.tempString pc.toCallee str).source
  obtain ⟨d,hd,gd⟩ := x491a (pc.site stageFound).start (pc.loaded.read (ea.symm ▸ cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x491e hd
  have base : gpr d 13 = decoded := by rw [gd,gc,gb,ga]; exact ptr
  rw [base] at ge
  obtain ⟨f,hf,gf⟩ := x4921 he
  obtain ⟨g,hg,gg⟩ := x4924 hf
  have pg := pc.later hg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  obtain ⟨v,w⟩ := x4927 (pg.site stageFound) pg.pushRoom
  obtain ⟨r,pr,len,keep⟩ := pg.strlen (bs := xs) w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [hg.mem,gg,gf,ge,gd]; exact text)
  obtain ⟨u,hu,gu⟩ := x492c (pr.site stageFound).start
  have pu := pr.later hu (by rw [gu]; rfl) (by rw [gu]; rfl)
    (by rw [gu]; rfl) (by rw [gu]; rfl) (by rw [gu]; rfl)
  refine ⟨u,pu,by rw [gu]; exact len,?_,?_⟩
  · rw [gu,keep 13 (by decide),gg,gf,ge,gd,gc,gb,ga]; exact count
  · rw [gu]; exact (keep 12 (by decide)).trans (by rw [gg,gf,ge,gd,gc,gb,ga]; exact zero)

theorem addLengths (p : AddAt s t ancestor 0x48dc tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (src : dword t 1 = BitVec.ofNat 32 data) :
    ∃ u, AddAt s u ancestor 0x492f tag id data ∧
      gpr u 0 = BitVec.ofNat 64 xs.length ∧ gpr u 9 = BitVec.ofNat 64 ys.length ∧ gpr u 12 = 0 := by
  obtain ⟨a,pa,len,base⟩ := addPayloadLength p h src
  obtain ⟨b,hb,gb⟩ := x48fc (pa.site stageFound).start
  rw [len] at gb
  obtain ⟨c,hc,gc⟩ := x48ff hb
  rw [BitVec.xor_self] at gc
  obtain ⟨d,hd,gd⟩ := x4902 hc
  obtain ⟨e,he,ge,fe⟩ := x4907 hd
  obtain ⟨f,hf,gf⟩ := x490a he
  have idx : dword d 15 = BitVec.ofNat 32 id := by rw [dword,gd,gc,gb]; exact pa.ident
  rw [fe,idx] at hf
  have pf := pa.later hf (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl)
    (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl)
  have count : gpr f 9 = BitVec.ofNat 64 ys.length := by rw [gf,ge,gd,gc,gb]; rfl
  have zero : gpr f 12 = 0 := by rw [gf,ge,gd,gc]; rfl
  have name := h.name
  split at name
  · next z =>
    rw [z] at pf ⊢
    exact ⟨f,pf,by rw [gf,ge,gd,name]; rfl,count,zero⟩
  · next nz =>
    have ne : BitVec.ofNat 32 id ≠ 0 := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by have := name.small; omega)]; exact nz
    rw [beq_eq_false_iff_ne.mpr ne] at pf
    exact addIdLength pf h name (by rw [gf,ge,gd,gc,gb]; exact base) count zero

end JobChannel.HTTPS.Agent.ServiceElf.Decode
