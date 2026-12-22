import Harness.Proofs.HighTextFieldLoop

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {allow : Bool} {r : Option Bytes} {ch : UInt8}

variable [StackModel σ] [Separate σ]

theorem entered (h : ProtectedActive code s t 0x2a8d) (input : Remaining t.external (gpr s 7) stop xs)
    (loc : gpr t 12 = gpr s 7) (cap : dword t 15 = word32 n)
    (flag : dword t 3 ≠ 0 ↔ allow = true) (zero : gpr t 14 = 0) (small : n+1 < 2^32) :
    BothResult s stop (tail n 0 allow xs) := by
  obtain ⟨p,v,bound⟩ := input
  have input : Remaining t.external (gpr s 7) stop xs := ⟨p,v,bound⟩
  obtain ⟨a,pa,ga⟩ := step2a8d (PrivateCursor.start h.toSite) (by rw [loc]; exact h.saved.live.read (.inl v.count))
  obtain ⟨b,pb,gb,fb⟩ := step2a92 pa
  obtain ⟨c,pc,gc⟩ := step2a94 pb
  have len : dword a 0 = word32 xs.length := by rw [dword,ga,loc,v.len]; exact low32 _
  rw [fb,len] at pc
  by_cases nil : xs = []
  · subst xs
    rw [tail_nil]
    exact fail (h.move pc (by rw [gc,gb,ga]; rfl)) (by rw [gc,gb,ga]; exact zero)
  rw [Controller.UTF8.nonzero (List.length_pos_iff.mpr nil) v.small] at pc
  obtain ⟨d,pd,gd⟩ := step2a9a pc
  obtain ⟨u,pu,gu⟩ := step2a9d pd
  rw [BitVec.xor_self] at gd gu
  apply loop
  rw [Restart,ite_eq_right nil]
  refine ⟨u,⟨h.move pu (by rw [gu,gd,gc,gb,ga]; rfl),
    ⟨?_,?_,?_,?_,?_,by omega⟩,pu.mem.symm ▸ input⟩,?_⟩
  · rw [gu,gd,gc,gb,ga]; exact loc
  · rw [dword,gu,gd,gc,gb,ga,Nat.zero_add]; exact cap
  · rw [dword,gu,gd]; rfl
  · rw [dword,gu,gd,gc,gb,ga]; exact flag
  · rw [gu]; rfl
  · rw [dword,gu,gd,gc,gb]; exact len

theorem string_field_ret (site : Binary.Site code s 0x2a5b) (args : ParserArgs s p xs)
    (cap : dword s 6 = word32 n) (small : n+1 < 2^32)
    (empty : dword s 2 ≠ 0 ↔ allow = true) (safe : SafeReturn (stackTop s)) :
    BothResult s (p.toNat + xs.length) ((field n allow xs).map Prod.snd) := by
  obtain ⟨a,ha,_⟩ := saveFrame site args.start
  obtain ⟨b,hb,v,kb⟩ := protectedActiveStart ha args found (step2a68 ha.toSite) safe
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr b r = gpr s r :=
    fun r n m => (kb r (by simpa using n)).trans (ha.keep r n m)
  obtain ⟨c,pc,gc⟩ := step2a69 (PrivateCursor.start hb.toSite)
  obtain ⟨d,pd,gd⟩ := step2a6b pc
  obtain ⟨e,pe,ge⟩ := step2a6e pd
  obtain ⟨f,pf,gf⟩ := step2a71 pe
  obtain ⟨g,pg,gg⟩ := step2a78 pf
  have hg := hb.move pg (by rw [gg,gf,ge,gd,gc]; rfl)
  obtain ⟨u,hu⟩ := hg.literal protectedEat found (Nat.lt_of_lt_of_le (by decide) site.wide)
    (step2a7d pg.toSite) (pg.mem.symm ▸ v)
    (by rw [gg,gf,ge,gd,gc]; exact keep _ (by decide) (by decide)) stringImage.1
    (by rw [gg,gf]; rfl) (by rw [dword,gg]; rfl)
  obtain ⟨j,pj,gj⟩ := step2a82 (PrivateCursor.start hu.point.toSite)
  obtain ⟨k,pk,gk,fk⟩ := step2a85 pj
  obtain ⟨l,pl,gl⟩ := step2a87 pk
  have eax : dword j 0 = (Eat.verdict (eat xs [34])).setWidth 32 := by
    rw [dword,gj]; exact congrArg (BitVec.setWidth 32) hu.value
  rw [fk,eax] at pl
  have point := hu.point.move pl (by rw [gl,gk,gj]; rfl)
  have z : gpr l 14 = 0 := by rw [gl,gk,gj,BitVec.xor_self]; rfl
  rw [fieldEq]
  cases eq : eat xs [34] with
  | none =>
    rw [eq] at point
    exact fail point z
  | some ys =>
    rw [eq] at point
    have input := hu.remaining (stop := p.toNat + xs.length) rfl (pg.mem.symm ▸ v)
    rw [eq] at input
    refine entered (xs := ys) point (pl.mem.symm ▸ input) ?_ ?_ ?_ z small
    · rw [gl,gk,gj]
      change gpr u 12 = _
      rw [hu.kept 12 (by decide),gg,gf,ge,gd,gc]; exact keep _ (by decide) (by decide)
    · rw [dword,gl,gk,gj]
      change (gpr u 15).setWidth 32 = _
      rw [hu.kept 15 (by decide),gg,gf,ge,gd]
      change ((dword c 6).setWidth 64).setWidth 32 = _
      rw [low32,dword,gc]
      change (gpr b 6).setWidth 32 = _
      rw [keep 6 (by decide) (by decide)]; exact cap
    · rw [dword,gl,gk,gj]
      change (gpr u 3).setWidth 32 ≠ 0 ↔ _
      rw [hu.kept 3 (by decide),gg,gf,ge,gd,gc]
      change ((dword b 2).setWidth 64).setWidth 32 ≠ 0 ↔ _
      rw [low32,dword,keep 2 (by decide) (by decide)]; exact empty

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
