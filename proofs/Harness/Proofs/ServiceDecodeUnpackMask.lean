import Harness.Proofs.ServiceDecodeUnpackExtra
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

namespace Fields
variable {bits : BitVec 32} {ok : Bool}

structure Valid (s t : X86.State σ) (pc : Nat) (bits : BitVec 32) : Prop extends At s t pc where
  strings : gpr t 14 = decoded
  tableBase : gpr t 6 = values
  current : dword t 12 = bits

def Pass (s t : X86.State σ) (bits : BitVec 32) (ok : Bool) : Prop :=
  if ok then Valid s t 0x45b9 bits else At s t 0x45d1

def accepts (k kind : Nat) := (BitVec.ofNat 32 (mask k)).getLsbD kind

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem At.localRead (p : At s t pc) (k : Nat) (le : k ≤ 80) :
    DataReadable t (gpr t 5 + (-BitVec.ofNat 64 k)) 8 := by
  rw [p.frame]; exact p.loaded.read (p.args.area k le)

theorem finishTest (p : Valid s t 0x45af bits) (test : dword t 0 = if ok then 1 else 0) :
    ∃ u, Pass s u bits ok ∧ u.external = t.external := by
  obtain ⟨a,ha,ga,fa⟩ := x45af p.site.start
  obtain ⟨b,hb,gb⟩ := x45b1 ha
  rw [fa,test] at hb
  cases ok
  · obtain ⟨c,hc,gc⟩ := x45b3 hb
    have pc := p.toAt.later hc (by rw [gc,gb,ga]) (by rw [gc,gb,ga])
    exact ⟨c,pc,hc.mem⟩
  ·
    have pb := p.toAt.later hb (by rw [gb,ga]) (by rw [gb,ga])
    have valid : Valid s b 0x45b9 bits :=
      ⟨pb,by rw [gb,ga]; exact p.strings,by rw [gb,ga]; exact p.tableBase,
        by rw [dword,gb,ga]; exact p.current⟩
    exact ⟨b,valid,hb.mem⟩

omit [StackModel σ] [Separate σ] in
theorem loadMask (ro : Constants m) (hk : k < 25) :
    memLoad m (pcAt (extraAt k + 24)) 32 = BitVec.ofNat 32 (mask k) := by
  obtain ⟨pin,small⟩ := maskBytes hk
  apply BitVec.eq_of_toNat_eq
  have data := ro.data pin
  rw [le32] at data
  rw [resident32 data,le32_exact small,u32_nat small]

theorem testMask (p : ExtraScan s t 0x4595 i k bs) (hk : k < 25)
    (small : i ≤ 65536) (kind : n < 32) (tag : field32 s.external (cell i 0) n)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits) :
    ∃ u, Pass s u bits (accepts k n) ∧ u.external = t.external := by
  have addr : gpr t 15 + (gpr t 12 <<< (0 : Nat)) + 0x18 = pcAt (extraAt k + 24) := by
    rw [p.base,p.index,BitVec.shiftLeft_zero,BitVec.add_comm (BitVec.ofNat 64 (k*28)),
      extraAt,pcAt,pcAt,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have := constantAddr (i := extraAt k + 24) (by unfold extraAt; omega)
  unfold extraAt at this
  have rd : DataReadable t (pcAt (extraAt k + 24)) 4 :=
    p.constants.readable t rfl _ _ (by unfold extraAt; omega) (by unfold extraAt; omega)
  obtain ⟨a,ha,ga⟩ := x4595 p.site.start (addr.symm ▸ rd)
  rw [addr,loadMask p.constants hk] at ga
  have pa := p.toAt.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc : gpr a 3 + 0 = cell i 0 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,ga]; exact p.row
  obtain ⟨b,hb,gb⟩ := x459a pa.site.start (pa.loaded.read (loc.symm ▸ cell_area small (by decide)))
  rw [loc,pa.table small (by decide),show memLoad _ _ 32 = _ from tag] at gb
  obtain ⟨c,hc,gc⟩ := x459c hb
  obtain ⟨d,hd,gd,fd⟩ := x459e hc
  have tagReg : dword c 2 = BitVec.ofNat 32 n := by
    rw [dword,gc,gb]; exact low32 _
  have maskReg : dword c 1 = BitVec.ofNat 32 (mask k) := by
    rw [dword,gc,gb,ga]; exact low32 _
  rw [maskReg,tagReg,bitOffset,u32_nat (by omega),Nat.mod_eq_of_lt kind] at fd
  obtain ⟨e,he,ge⟩ := x45a1 hd
  have zero : gpr d 0 = 0 := by rw [gd,gc,BitVec.xor_self]; rfl
  rw [fd,zero] at ge
  have pe := pa.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
  obtain ⟨f,hf,gf⟩ := x45a4 pe.site.start (pe.localRead 48 (by decide))
  rw [pe.frame 48,he.mem,ha.mem] at gf
  obtain ⟨g,hg,gg⟩ := x45a8 hf
  have pg := pe.later hg (by rw [gg,gf]; rfl) (by rw [gg,gf]; rfl)
  have val : Valid s g 0x45af bits := ⟨pg,
    by rw [gg,gf,ge,gd,gc,gb,ga]; exact p.strings,by rw [gg]; rfl,
    by rw [dword,gg,gf]; exact saved⟩
  obtain ⟨u,pu,mem⟩ := finishTest (ok := accepts k n) val (by
    rw [dword,gg,gf,ge,accepts]
    cases (BitVec.ofNat 32 (mask k)).getLsbD n <;> rfl)
  exact ⟨u,pu,mem.trans (hg.mem.trans (he.mem.trans ha.mem))⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
