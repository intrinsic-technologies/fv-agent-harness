import Harness.Proofs.ServiceHistoryQuoteLoop

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

variable [StackModel σ] [Separate σ]

theorem entered (h : Active code s t 0x2f8a) (src : Source s 0 raw)
    (loc : gpr t 3 = gpr s 7) (bp : gpr t 5 = slotSP s 1)
    (base : gpr t 14 = gpr s 6) (size : dword t 15 = word32 raw.length)
    (rem : Remaining t.external (gpr s 7) stop xs) :
    Result s stop (eat xs (escape raw ++ [34])) := by
  obtain ⟨a,pa,ga,fa⟩ := at2f8a h.toSite.start
  obtain ⟨b,pb,gb⟩ := at2f8d pa
  rw [fa,size] at pb
  by_cases empty : raw = []
  · subst raw
    exact close (h.move pb (by rw [gb,ga])) (by rw [gb,ga,loc]) (pb.mem.symm ▸ rem)
  have small := src.small
  rw [Nat.zero_add] at small
  rw [Controller.UTF8.nonzero (List.length_pos_iff.mpr empty) small] at pb
  obtain ⟨c,pc,gc⟩ := at2f93 pb
  obtain ⟨d,pd,gd⟩ := at2f96 pc
  obtain ⟨u,pu,gu⟩ := at2f99 pd
  apply loop (t := u) (i := 0)
  rw [ite_eq_right empty]
  refine ⟨h.move pu (by rw [gu,gd,gc,gb,ga]; rfl),⟨?_,?_,?_,?_,?_,?_⟩,
    src,pu.mem.symm ▸ rem⟩
  · rw [gu,gd,gc,gb,ga]; exact loc
  · rw [gu,gd,gc,gb,ga]; exact bp
  · rw [gu,gd,gc,Nat.zero_add]
    change (dword b 15).setWidth 64 = _
    have len : dword b 15 = word32 raw.length := by rw [dword,gb,ga]; exact size
    rw [len,widen32 small]
  · rw [gu]; rfl
  · rw [gu,gd,gc,gb,ga]; exact base
  · rw [gu,gd,BitVec.xor_self]; rfl

theorem quoted_ret (site : Binary.Site code s 0x2f5a) (args : ParserArgs s p xs)
    (fromHistory : (gpr s 6).toNat + raw.length ≤ 0x1008a7744)
    (source : Buffer s.external (gpr s 6) raw) (len : dword s 2 = word32 raw.length) :
    Result s (p.toNat + xs.length) (eat xs (quoted raw)) := by
  have small : raw.length < 2^32 := by
    have read := source.range
    unfold Readable Writable at read
    omega
  have src : Source s 0 raw :=
    ⟨by omega,by omega,by rw [bump_zero]; exact source⟩
  obtain ⟨a,ha,bp⟩ := save site args.start
  obtain ⟨b,hb,v,kb⟩ := activeStart ha args found (at2f67 ha.toSite)
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr b r = gpr s r :=
    fun r n m => (kb r (by simpa using n)).trans (ha.keep r n m)
  obtain ⟨c,pc,gc⟩ := at2f68 hb.toSite.start
  obtain ⟨d,pd,gd⟩ := at2f6b pc
  obtain ⟨e,pe,ge⟩ := at2f6e pd
  obtain ⟨f,pf,gf⟩ := at2f71 pe
  obtain ⟨g,pg,gg⟩ := at2f78 pf
  have hg := hb.move pg (by rw [gg,gf,ge,gd,gc]; rfl)
  obtain ⟨u,hu⟩ := hg.literal found (Nat.lt_of_lt_of_le (by decide) site.wide)
    (at2f7d pg.toSite) (pg.mem.symm ▸ v)
    (by rw [gg,gf,ge,gd,gc]; exact keep _ (by decide) (by decide)) stringImage.1
    (by rw [gg,gf]; rfl) (by rw [dword,gg]; rfl)
  obtain ⟨j,pj,gj,fj⟩ := at2f82 hu.point.toSite.start
  obtain ⟨k,pk,gk⟩ := at2f84 pj
  rw [fj,dword,hu.value] at pk
  have point := hu.point.move pk (by rw [gk,gj])
  rw [quoted,List.append_assoc,eatAppend]
  cases eq : eat xs [34] with
  | none =>
    rw [eq] at point
    exact fail point
  | some ys =>
    rw [eq] at point
    have input := hu.remaining (stop := p.toNat + xs.length) rfl (pg.mem.symm ▸ v)
    rw [eq] at input
    refine entered (xs := ys) point src ?_ ?_ ?_ ?_ (pk.mem.symm ▸ input)
    · rw [gk,gj,hu.kept 3 (by decide),gg,gf,ge,gd,gc]
      exact keep 7 (by decide) (by decide)
    · rw [gk,gj,hu.kept 5 (by decide),gg,gf,ge,gd,gc]
      exact (kb 5 (by decide)).trans bp
    · rw [gk,gj,hu.kept 14 (by decide),gg,gf,ge,gd,gc]
      exact keep 6 (by decide) (by decide)
    · rw [dword,gk,gj,hu.kept 15 (by decide),gg,gf,ge,gd,gc]
      change ((dword b 2).setWidth 64).setWidth 32 = _
      rw [low32,dword,keep 2 (by decide) (by decide)]; exact len

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
