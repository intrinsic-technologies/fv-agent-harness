import Harness.Proofs.ServiceDecodeLabelFrame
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable [Separate σ]

theorem LabelAt.strlen [StackModel σ] (p : LabelAt s t i) (w : Pushed t u 0xc8 (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ) (input : CText t.external (gpr t 7) bs) :
    ∃ v, LabelAt s v j ∧
      gpr v 0 = BitVec.ofNat 64 bs.length ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨low,high⟩ := p.args.room
  have eqSp : (stackPtr t).toNat = (stackPtr s).toNat - 24 := by rw [p.sp,p.args.room.sp 3 (by decide)]
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (Spills s 5) :=
    (init.widen (by unfold SpanAt Spills; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Spills; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have layout := libLayout room ok (by rw [retaddr]; exact target) Ulib.strlenFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u → ToolsArgs.CStringAt t' (gpr u 7) bs := by
    have := input.lo
    have := input.hi
    intro t' mem
    have live : Loaded t'.external := mem.symm ▸ d.live p.loaded
    rw [w.keep 7 (by decide)]
    exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold Spills; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
      (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
  obtain ⟨v,ret⟩ := Ulib.strlen_ret ⟨w.ready,w.rip,p.wide,ok.code Ulib.strlenFound⟩ layout src
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (Spills s 5) := ret.mem.symm ▸ d
  have := p.args.room.sp 1 (by decide)
  have := p.args.room.sp 2 (by decide)
  refine ⟨v,⟨⟨ret.ready,ret.rip.trans retaddr,p.wide,(ch.live p.loaded).code labelFound⟩,
    p.args,(p.path.join (walk_one w.step)).join ret.path.path,p.delta.trans ch,
    ?_,?_,?_,?_⟩,ret.value,saved⟩
  · rw [ret.mem,(spill room).load _ _ (by omega) (by unfold SpanAt; intros; omega),init.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.bp]
  · rw [ret.mem,(spill room).load _ _ (by omega) (by unfold SpanAt; intros; omega),init.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.bx]
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  · intro r hr
    have incl : ∀ r ∈ ([12,13,14,15] : List Reg), r ∈ preserved := by decide
    exact (saved r (incl r hr)).trans (p.keep r hr)

variable [StackModel σ]

theorem labelLength (p : LabelAt s t 0x4710) (src : CText t.external (gpr t 7 + gpr t 1) bs)
    (cap : dword t 3 = dword s 6) :
    ∃ u, LabelDone s u (if bs.length ≤ (dword s 6).toNat then 1 else 0) := by
  obtain ⟨a,ha,ga⟩ := x4710 p.toSite.start
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have room : Room a := by
    have := p.args.room.1
    have := p.args.room.2
    rw [Room,pa.sp,p.args.room.sp 3 (by decide)]
    omega
  have := room.push
  obtain ⟨b,w⟩ := x4713 pa.toSite (pa.loaded.write (.inr (.inl (by unfold Room at room; omega))))
  obtain ⟨c,pc,len,keep⟩ := pa.strlen (bs := bs) w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [ha.mem,ga]; exact src)
  obtain ⟨d,hd,gd⟩ := x4718 pc.toSite.start
  obtain ⟨e,he,ge⟩ := x471b hd
  have ebx : dword d 3 = dword s 6 := by rw [dword,gd]; change (gpr c 3).setWidth 32 = _; rw [keep 3 (by decide),ga]; exact cap
  rw [ebx] at ge
  obtain ⟨f,hf,gf⟩ := x471d he
  rw [BitVec.xor_self] at gf
  obtain ⟨g,hg,gg,fg⟩ := x471f hf
  obtain ⟨r,hr,gr⟩ := x4722 hg
  have pr := pc.later hr (by rw [gr,gg,gf,ge,gd]; rfl) (by rw [gr,gg,gf,ge,gd]; rfl)
    (by rw [gr,gg,gf,ge,gd]; rfl) (by rw [gr,gg,gf,ge,gd]; rfl) (by rw [gr,gg,gf,ge,gd]; rfl)
  have a1 : gpr f 1 = BitVec.ofNat 64 bs.length := by rw [gf,ge,gd,len]; rfl
  have a2 : gpr f 2 = (dword s 6).setWidth 64 := by rw [gf,ge]; rfl
  have bound := src.hi
  rw [fg,a1,a2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := (dword s 6).isLt; omega)] at gr
  apply labelReturn pr
  rw [gr,gg,gf]
  by_cases hl : bs.length ≤ (dword s 6).toNat
  · rw [decide_eq_true hl,ite_eq_left hl]; change mergeGPR 8 1 0 = 1; decide
  · rw [decide_eq_false hl,ite_eq_right hl]; change mergeGPR 8 0 0 = 0; decide

end JobChannel.HTTPS.Agent.ServiceElf.Decode
