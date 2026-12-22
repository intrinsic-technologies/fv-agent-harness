import Harness.Proofs.ServiceLaunchUnicast
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

section
omit [Bindings]

def digit (b : BitVec 8) := decide ((b + (-0x30#64).setWidth 8).toNat < 10)
def letter (b : BitVec 8) := decide (((b &&& 0xdf) + 0xbf).toNat < 26)
def tableIndex (b : BitVec 8) := b.setWidth 32 + 0xffffffd3
def symbol (b : BitVec 8) :=
  decide ((tableIndex b).toNat ≤ 50) &&
    (0x4000000000003 : Word).getLsbD (bitOffset ((tableIndex b).setWidth 64))

theorem byteTests (b : UInt8) : tokenTest b =
    (digit b.toBitVec || letter b.toBitVec || symbol b.toBitVec) := by
  have all : ∀ i : Fin 256, let v := UInt8.ofNat i.val
                            tokenTest v = (digit v.toBitVec || letter v.toBitVec || symbol v.toBitVec) := by
    decide +kernel
  simpa only [UInt8.ofNat_toNat] using all ⟨b.toNat,b.toNat_lt⟩

theorem trimByte (x : Word) : ((x.setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide)]

end

variable [DataModel σ] {b : UInt8}

theorem symbolPath (h : StartupCursor origin s 0x19d6) (byte : octet s 9 = b.toBitVec)
    (table : gpr s 6 = 0x4000000000003) :
    ∃ t, StartupCursor origin t (if symbol b.toBitVec then 0x19ea else 0x19f4) ∧
      Keep s t [9] := by
  change (gpr s 9).setWidth 8 = b.toBitVec at byte
  obtain ⟨k,hk,gk⟩ := at19d6 h
  obtain ⟨l,hl,gl⟩ := at19da hk
  obtain ⟨m,hm,gm,fm⟩ := at19de hl
  obtain ⟨n,hn,gn⟩ := at19e2 hm
  have kn : Keep s n [9] := by
    intro r hr
    have ne : r ≠ 9 := by simpa using hr
    rw [gn,gm,gl,gk]
    simp only [setReg,ne,ite_false]
  have ix : gpr l 9 = (tableIndex b.toBitVec).setWidth 64 := by
    simp +decide only [tableIndex,gl,dword,gk,octet,setReg,↓reduceIte,low32,byte]
  rw [fm,dword,ix,low32] at hn
  unfold symbol
  cases ok : decide ((tableIndex b.toBitVec).toNat ≤ 50) with
  | false => rw [ok] at hn; exact ⟨n,hn,kn⟩
  | true =>
    rw [ok] at hn
    obtain ⟨r,hr,gr,fr⟩ := at19e4 hn
    obtain ⟨t,ht,gt⟩ := at19e8 hr
    have key : gpr n 9 = (tableIndex b.toBitVec).setWidth 64 := by rw [gn,gm,ix]
    rw [fr,kn 6 (by decide),key,table] at ht
    rw [Bool.true_and]
    cases eq : (0x4000000000003 : Word).getLsbD (bitOffset ((tableIndex b.toBitVec).setWidth 64)) <;>
      rw [eq] at ht <;> exact ⟨t,ht,fun z hz => by rw [gt,gr]; exact kn z hz⟩

theorem letterPath (h : StartupCursor origin s 0x19c5) (byte : octet s 9 = b.toBitVec) :
    ∃ t, StartupCursor origin t (if letter b.toBitVec then 0x19ea else 0x19d6) ∧
      Keep s t [10] := by
  change (gpr s 9).setWidth 8 = b.toBitVec at byte
  obtain ⟨e,he,ge⟩ := at19c5 h
  obtain ⟨f,hf,gf⟩ := at19c8 he
  obtain ⟨g,hg,gg⟩ := at19cc hf
  obtain ⟨i,hi,gi,fi⟩ := at19d0 hg
  obtain ⟨j,hj,gj⟩ := at19d4 hi
  have kj : Keep s j [10] := by
    intro r hr
    have ne : r ≠ 10 := by simpa using hr
    rw [gj,gi,gg,gf,ge]
    simp only [setReg,ne,ite_false]
  have letterFlag : cond i 2 = letter b.toBitVec := by
    rw [fi]
    simp +decide only [octet,dword,gg,gf,ge,setReg,↓reduceIte,narrow,trimByte,
      byte]
    rfl
  rw [letterFlag] at hj

  exact ⟨j,hj,kj⟩

theorem digitPath (h : StartupCursor origin s 0x19bb) (byte : octet s 9 = b.toBitVec) :
    ∃ t, StartupCursor origin t (if digit b.toBitVec then 0x19ea else 0x19c5) ∧
      Keep s t [10] := by
  obtain ⟨a,ha,ga⟩ := at19bb h
  obtain ⟨c,hc,gc,fc⟩ := at19bf ha
  obtain ⟨d,hd,gd⟩ := at19c3 hc
  change (gpr s 9).setWidth 8 = b.toBitVec at byte
  have digitFlag : cond c 2 = digit b.toBitVec := by
    rw [fc,octet,ga]
    change decide (((((gpr s 9 + (-0x30#64)).setWidth 32).setWidth 64).setWidth 8).toNat < 10) = _
    rw [trimByte,BitVec.setWidth_add _ _ (by decide),byte]; rfl
  have kd : Keep s d [10] := by
    intro j hj
    rw [gd,gc,ga,setReg,ite_eq_right (by simpa using hj)]
  rw [digitFlag] at hd
  exact ⟨d,hd,kd⟩

theorem tokenPath (h : StartupCursor origin s 0x19bb) (byte : octet s 9 = b.toBitVec)
    (table : gpr s 6 = 0x4000000000003) :
    ∃ t, StartupCursor origin t (if tokenTest b then 0x19ea else 0x19f4) ∧
      Keep s t [9,10] := by
  rw [byteTests]

  obtain ⟨a,ha,ka⟩ := digitPath h byte
  cases d : digit b.toBitVec with
  | true => rw [d] at ha; exact ⟨a,ha,fun j hj => ka j (by simp at hj ⊢; exact hj.2)⟩
  | false =>
    rw [d] at ha
    obtain ⟨c,hc,kc⟩ := letterPath ha (b := b) (by rw [octet,ka 9 (by decide)]; exact byte)
    have cut : Keep s c [10] := fun r hr => (kc r hr).trans (ka r hr)
    cases l : letter b.toBitVec with
    | true => rw [l] at hc; exact ⟨c,hc,fun j hj => cut j (by simp at hj ⊢; exact hj.2)⟩
    | false =>
      rw [l] at hc
      obtain ⟨t,ht,kt⟩ := symbolPath hc (b := b) (by rw [octet,cut 9 (by decide)]; exact byte)
        ((cut 6 (by decide)).trans table)
      simp only [Bool.false_or]
      exact ⟨t,ht,fun r hr => (kt r (by simp at hr ⊢; exact hr.1)).trans
        (cut r (by simp at hr ⊢; exact hr.2))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
