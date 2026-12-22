import Harness.Proofs.ProcessService.HighLabelSpec
import Harness.Proofs.ProcessService.HighLabelAddOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Insert
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open Transport
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t : X86.State σ}
  {xs ys : Bytes}

variable {P : Nat → Prop} {ancestor : X86.State σ} {n : Nat}
variable {num size tag id data : Nat}

variable [Separate σ] [StackModel σ]

theorem addReturn (p : Callee s t 0x497f P)
    (path : CertWalk s t) (safe : SafeReturn (stackTop s))
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j)
    (result : dword t 12 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, Back s u t.external (BitVec.ofNat 64 n) ∧
      Changed s.external u.external (fun j => Spills s 9 j ∨ P j) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x497f (CertCursor.start (p.site stageFound))
  obtain ⟨b,hb,gb⟩ := x4982 ha
  have endState : Exiting stageCode s b 0x4986 6 t.external (BitVec.ofNat 64 n) := by
    refine ⟨⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩,path.join hb.cert⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,result]; exact u32_widen small
  obtain ⟨u,r,cert⟩ := stageRestore (p.layout off) endState safe
  exact ⟨u,r,r.mem.symm ▸ p.total,cert⟩

def Rejected (s : X86.State σ) :=
  ∃ u, Back s u u.external 0 ∧ Changed s.external u.external (Spills s 9) ∧ CertWalk s u

theorem rejectAdd (p : Callee s t 0x497f Nowhere) (path : CertWalk s t)
    (safe : SafeReturn (stackTop s)) (result : dword t 12 = 0) : Rejected s := by
  obtain ⟨u,r,d,cert⟩ := addReturn (n := 0) p path safe (by simp [Nowhere]) result (by decide)
  refine ⟨u,?_,d.widen (fun j h => h.resolve_right (by simp [Nowhere])),cert⟩
  rw [r.mem]; exact r

theorem addGuard (site : Binary.Site stageCode s 0x48b6)
    (h : AddArgs s ancestor num size tag id data xs ys) (safe : SafeReturn (stackTop s)) :
    (if num = 8 then Rejected s else
      ∃ t, AddAt s t ancestor 0x48dc tag id data ∧ dword t 1 = BitVec.ofNat 32 data ∧ CertWalk s t) := by
  obtain ⟨a,pa,bp⟩ := stageSave (savedLayout h.room h.loaded h.target stageFound) site
  have cur : Loaded a.external := pa.mem.symm ▸ (changeSaved h.room 6 (by decide)).live h.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,h.room.sp 7 (by decide)]
  obtain ⟨lo,hi⟩ := h.room
  obtain ⟨b,w,push⟩ := x48c3 pa.toSite (cur.write (.inr (.inl (by omega))))
  have pb := Callee.enter h.toCalleeArgs pa.toSaving bp w
  obtain ⟨c,hc,gc⟩ := x48c4 (CertCursor.start (pb.site stageFound))
  rw [BitVec.xor_self] at gc
  have pc := pb.later hc.toCursor (by rw [gc]; rfl) (by rw [gc]; rfl)
  have batch : gpr c 7 = frameAt ancestor 480 := by
    rw [gc]
    exact (w.keep 7 (by decide)).trans ((pa.keep 7 (by decide) (by decide)).trans h.loc)
  have dst : gpr c 7 + 0 = frameAt ancestor 480 := by
    rw [batch,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  have := h.parent.localNat 480 (by decide)
  have := h.parent.depth
  have := h.parent.room.2
  obtain ⟨d,hd,gd,fd⟩ := x48c7 (CertCursor.start (pc.site stageFound))
    (by rw [dst]; exact pc.loaded.read (.inr (.inl (by omega))))
  obtain ⟨e,he,ge⟩ := x48ca hd
  rw [fd,dst,h.countNow pc] at he
  have pe := pc.later he.toCursor (by rw [ge,gd]) (by rw [ge,gd])
  have path : CertWalk s e := pa.cert.join (.cons push (hc.cert.join he.cert))
  split
  · next full =>
    rw [full] at pe
    apply rejectAdd pe path safe
    rw [dword,ge,gd,gc]; rfl
  · next ok =>
    have := h.count
    have ne : BitVec.ofNat 32 num ≠ 8 := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact ok
    rw [beq_eq_false_iff_ne.mpr ne] at pe
    obtain ⟨f,hf,gf⟩ := x48d0 (CertCursor.start (pe.site stageFound))
    obtain ⟨g,hg,gg⟩ := x48d3 hf
    obtain ⟨k,hk,gk⟩ := x48d6 hg
    have pk := pe.later hk.toCursor (by rw [gk,gg,gf]; rfl) (by rw [gk,gg,gf]; rfl)
    have loc : gpr k 5 + (-44#64) = tagSlot s := by rw [pk.bp]; rfl
    obtain ⟨u,wu⟩ := x48d9 (pk.site stageFound)
      (by rw [loc]; exact pk.loaded.write h.toCalleeArgs.tagArea)
    rw [loc] at wu
    have := h.toCalleeArgs.tagNat
    obtain ⟨pu,_,st⟩ := pk.store wu.toPutBlock h.toCalleeArgs.tagArea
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
    refine ⟨u,⟨pu,?_,st,?_,?_⟩,?_,path.join (hk.cert.join (.one wu.cert))⟩
    · rw [wu.regs,gk,gg,gf,ge,gd]; exact batch
    · rw [dword,wu.regs,gk,gg,id',u32_widen (by have := h.idBound; omega)]
      exact u32_narrow
    · rw [dword,wu.regs,gk,gg,gf,data',u32_widen (by have := h.payload.small; omega)]
      exact u32_narrow
    · rw [dword,wu.regs,gk,gg,gf]; exact data'

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Insert
