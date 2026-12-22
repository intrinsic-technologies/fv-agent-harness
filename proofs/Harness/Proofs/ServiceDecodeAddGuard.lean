import Harness.Proofs.ServiceDecodeAddState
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

def tagSlot (s : X86.State σ) := frameAt s 44

omit [StackModel σ] [Separate σ] in
theorem CalleeArgs.tagNat (h : CalleeArgs s) : (tagSlot s).toNat = (stackPtr s).toNat - 52 := by
  have := h.room.1
  have eq := h.room.sp 1 (by decide)
  rw [tagSlot,frameAt,← BitVec.sub_eq_add_neg,sub_nat (by change 44 ≤ _; omega),eq]
  change _ - 44 = _
  omega

omit [StackModel σ] [Separate σ] in
theorem CalleeArgs.tagArea (h : CalleeArgs s) : Area (tagSlot s) 4 := by
  have := h.tagNat
  obtain ⟨lo,hi⟩ := h.room
  exact .inr (.inl (by omega))

structure AddAt (s t ancestor : X86.State σ) (pc tag id data : Nat) : Prop
    extends Callee s t pc Nowhere where
  batch : gpr t 3 = frameAt ancestor 480
  saved : field32 t.external (tagSlot s) tag
  ident : dword t 15 = BitVec.ofNat 32 id
  payload : dword t 14 = BitVec.ofNat 32 data

theorem addReturn (p : Callee s t 0x497f P)
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j)
    (result : dword t 12 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, Back s u t.external (BitVec.ofNat 64 n) ∧
      Changed s.external u.external (fun j => Spills s 9 j ∨ P j) := by
  obtain ⟨a,ha,ga⟩ := x497f (p.site stageFound).start
  obtain ⟨b,hb,gb⟩ := x4982 ha
  have endState : Exiting stageCode s b 0x4986 6 t.external (BitVec.ofNat 64 n) := by
    refine ⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,result]; exact u32_widen small
  obtain ⟨u,r⟩ := stageRestore (p.layout off) endState
  exact ⟨u,r,r.mem.symm ▸ p.total⟩

def AddReject (s : X86.State σ) :=
  ∃ u, Back s u u.external 0 ∧ Changed s.external u.external (Spills s 9)

theorem rejectAdd (p : Callee s t 0x497f Nowhere) (result : dword t 12 = 0) : AddReject s := by
  obtain ⟨u,r,d⟩ := addReturn (n := 0) p (by simp [Nowhere]) result (by decide)
  refine ⟨u,?_,d.widen (fun j h => h.resolve_right (by simp [Nowhere]))⟩
  rw [r.mem]; exact r

theorem addGuard (site : Binary.Site stageCode s 0x48b6)
    (h : AddArgs s ancestor num size tag id data xs ys) :
    (if num = 8 then AddReject s else
      ∃ t, AddAt s t ancestor 0x48dc tag id data ∧ dword t 1 = BitVec.ofNat 32 data) := by
  obtain ⟨a,pa,bp⟩ := stageSave (savedLayout h.room h.loaded h.target stageFound) site
  have cur : Loaded a.external := pa.mem.symm ▸ (changeSaved h.room 6 (by decide)).live h.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,h.room.sp 7 (by decide)]
  obtain ⟨lo,hi⟩ := h.room
  obtain ⟨b,w⟩ := x48c3 pa.toSite (cur.write (.inr (.inl (by omega))))
  have pb := Callee.enter h.toCalleeArgs pa bp w
  obtain ⟨c,hc,gc⟩ := x48c4 (pb.site stageFound).start
  rw [BitVec.xor_self] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have batch : gpr c 7 = frameAt ancestor 480 := by
    rw [gc]
    exact (w.keep 7 (by decide)).trans ((pa.keep 7 (by decide) (by decide)).trans h.loc)
  have dst : gpr c 7 + 0 = frameAt ancestor 480 := by
    rw [batch,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  have := h.parent.localNat 480 (by decide)
  have := h.parent.depth
  have := h.parent.room.2
  obtain ⟨d,hd,gd,fd⟩ := x48c7 (pc.site stageFound).start
    (by rw [dst]; exact pc.loaded.read (.inr (.inl (by omega))))
  obtain ⟨e,he,ge⟩ := x48ca hd
  rw [fd,dst,h.countNow pc] at he
  have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
  split
  · next full =>
    rw [full] at pe
    apply rejectAdd pe
    rw [dword,ge,gd,gc]; rfl
  · next ok =>
    have := h.count
    have ne : BitVec.ofNat 32 num ≠ 8 := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact ok
    rw [beq_eq_false_iff_ne.mpr ne] at pe
    obtain ⟨f,hf,gf⟩ := x48d0 (pe.site stageFound).start
    obtain ⟨g,hg,gg⟩ := x48d3 hf
    obtain ⟨k,hk,gk⟩ := x48d6 hg
    have pk := pe.later hk (by rw [gk,gg,gf]; rfl) (by rw [gk,gg,gf]; rfl)
    have loc : gpr k 5 + (-44#64) = tagSlot s := by rw [pk.bp]; rfl
    obtain ⟨u,wu⟩ := x48d9 (pk.site stageFound)
      (by rw [loc]; exact pk.loaded.write h.toCalleeArgs.tagArea)
    rw [loc] at wu
    have := h.toCalleeArgs.tagNat
    obtain ⟨pu,_,st⟩ := pk.store wu h.toCalleeArgs.tagArea
      (by intro j w; left; unfold SpanAt at w; omega) (by decide) (by decide)
    have arg (r : Reg) (r4 : r ≠ 4) (r5 : r ≠ 5) :
        (gpr b r).setWidth 32 = dword s r := by
      rw [w.keep r (by simpa using r4),pa.keep r r4 r5]; rfl
    have tag' : dword k 6 = BitVec.ofNat 32 tag := by
      rw [dword,gk,gg,gf,ge,gd,gc]; exact (arg 6 (by decide) (by decide)).trans h.argTag
    rw [tag'] at st
    have data' : dword e 1 = BitVec.ofNat 32 data := by
      rw [dword,ge,gd,gc]; exact (arg 1 (by decide) (by decide)).trans h.argData
    have id' : dword f 2 = BitVec.ofNat 32 id := by
      rw [dword,gf,ge,gd,gc]; exact (arg 2 (by decide) (by decide)).trans h.argId
    refine ⟨u,⟨pu,?_,st,?_,?_⟩,?_⟩
    · rw [wu.regs,gk,gg,gf,ge,gd]; exact batch
    · rw [dword,wu.regs,gk,gg,id',u32_widen (by have := h.idBound; omega)]
      exact u32_narrow
    · rw [dword,wu.regs,gk,gg,gf,data',u32_widen (by have := h.payload.small; omega)]
      exact u32_narrow
    · rw [dword,wu.regs,gk,gg,gf]; exact data'

end JobChannel.HTTPS.Agent.ServiceElf.Decode
