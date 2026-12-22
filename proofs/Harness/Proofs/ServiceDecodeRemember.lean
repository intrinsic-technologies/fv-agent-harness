import Harness.Proofs.ServiceDecodeRememberCheck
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
variable [Separate σ] [StackModel σ]

theorem remember_run (site : Binary.Site rememberCode s 0x45e6)
    (args : CalleeArgs s) (h : Seen s.external seen)
    (arg : dword s 7 = BitVec.ofNat 32 i) (small : i ≤ 65536)
    (lookup : i ≠ 0 → MaybeString s.external i opt) :
    (if i = 0 then ∃ u, RememberDone s u seen seen 1 else
     match opt with
     | none => ∃ u, RememberDone s u seen seen 0
     | some bs =>
       if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
         ∃ u, RememberDone s u seen (seen ++ [bs]) 1
       else ∃ u, RememberDone s u seen seen 0) := by
  obtain ⟨a,pa,bp⟩ := rememberSave (savedLayout args.room args.loaded args.target rememberFound) site
  have cur : Loaded a.external := pa.mem.symm ▸ (changeSaved args.room 6 (by decide)).live args.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,args.room.sp 7 (by decide)]
  obtain ⟨lo,hi⟩ := args.room
  obtain ⟨b,w⟩ := x45f3 pa.toSite (cur.write (.inr (.inl (by omega))))
  have pb := Callee.enter args pa bp w
  obtain ⟨c,hc,gc⟩ := x45f4 (pb.site rememberFound).start
  obtain ⟨d,hd,gd,fd⟩ := x45fa hc
  obtain ⟨e,he,ge⟩ := x45fc hd
  have val : dword c 7 = BitVec.ofNat 32 i := by
    have eq : gpr c 7 = gpr s 7 := by
      rw [gc]; exact (w.keep 7 (by decide)).trans (pa.keep 7 (by decide) (by decide))
    rw [dword,eq]; exact arg
  rw [fd,val] at he
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  split
  · next empty =>
    rw [empty] at pe
    exact rememberSame pe h (by rw [dword,ge,gd,gc]; rfl) (by decide)
  · next nz =>
    have ne : BitVec.ofNat 32 i ≠ 0 := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact nz
    rw [beq_eq_false_iff_ne.mpr ne] at pe
    obtain ⟨f,hf,gf⟩ := x4602 (pe.site rememberFound).start
    have arg1 : dword e 7 = BitVec.ofNat 32 i := by rw [dword,ge,gd]; exact val
    rw [arg1,u32_widen (by omega)] at gf
    obtain ⟨g,hg,gg⟩ := x4604 hf
    have arg2 : dword f 7 = BitVec.ofNat 32 i := by rw [dword,gf]; exact arg1
    rw [arg2,u32_widen (by omega)] at gg
    obtain ⟨k,hk,gk⟩ := x4606 hg
    have idx : gpr g 0 = BitVec.ofNat 64 i := by rw [gg]; rfl
    rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gk
    obtain ⟨r,hr,gr⟩ := x460a hk
    obtain ⟨u,hu,gu⟩ := x4611 hr
    rw [BitVec.xor_self] at gu
    have pu := pe.later hu (by rw [gu,gr,gk,gg,gf]; rfl) (by rw [gu,gr,gk,gg,gf]; rfl)
    have check : CheckingId s u 0x4614 i :=
      ⟨pu,by rw [dword,gu,gr,gk,gg,gf]; exact u32_narrow,by rw [dword,gu]; rfl,
        by rw [gu,gr]; rfl,by rw [gu,gr,gk]; rfl⟩
    cases opt <;> exact rememberKind check h small (lookup nz)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
