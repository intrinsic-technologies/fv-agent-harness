import Kernel.Spec.PacketFilter

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.Direct.IngressFilter

open Kernel.Spec.PacketFilter

inductive Visit where
  | frame (offset bytes : Nat)
  | config (offset bytes : Nat)
  | branch (taken : Bool)
  | back

def addWord (f : ByteArray) (off n : Nat) (acc : UInt32) : UInt32 :=
  match n with
  | 0 => acc
  | 1 => acc + ((byteAt f off).toUInt32 <<< 8)
  | _ + 2 => acc + (loadBe16 f off).toUInt32

def loop (f : ByteArray) (off n : Nat) : Nat → UInt32 → UInt32 × List Visit
  | 0, acc => (acc, [.branch true, .branch true])
  | 1, acc =>
    (addWord f off (min n 1) acc, [.branch true, .branch false, .frame off 1])
  | fuel + 2, acc =>
    let rest := loop f (off+2) (n-2) fuel (addWord f off n acc)
    (rest.1, .branch false :: .frame off 1 :: .frame (off+1) 1 :: .back :: rest.2)

theorem loop_public (f g : ByteArray) (off n m fuel : Nat) (u v : UInt32) :
    (loop f off n fuel u).2 = (loop g off m fuel v).2 := by
  induction fuel using Nat.strongRecOn generalizing off n m u v with
  | ind fuel ih =>
    match fuel with
    | 0 | 1 => rfl
    | j+2 =>
      simp only [loop]
      rw [ih j (by omega) (off+2) (n-2) (m-2) (addWord f off n u) (addWord g off m v)]

private theorem add_two (f : ByteArray) (off n : Nat) (u : UInt32) :
    csumAddBytes u f off (n + 2) =
      csumAddBytes (u + (loadBe16 f off).toUInt32) f (off+2) n := by
  unfold csumAddBytes
  dsimp only
  rw [show (n+2)/2 = n/2+1 by omega, show (n+2)%2 = n%2 by omega,
    csumAddPairs, show off+2*(n/2+1) = off+2+2*(n/2) by omega]

private theorem consume (f : ByteArray) (off n : Nat) (u : UInt32) :
    csumAddBytes (addWord f off n u) f (off+2) (n-2) = csumAddBytes u f off n := by
  have zero (v : UInt32) (i : Nat) : csumAddBytes v f i 0 = v := rfl
  match n with
  | 0 => rw [Nat.zero_sub, zero, zero, addWord]
  | 1 =>
    rw [show 1 - 2 = 0 by rfl, zero, addWord]
    rfl
  | k+2 => rw [Nat.add_sub_cancel, addWord, add_two f off k u]

theorem loop_sum (f : ByteArray) (off n fuel : Nat) (u : UInt32) (fits : n ≤ fuel) :
    (loop f off n fuel u).1 = csumAddBytes u f off n := by
  induction fuel using Nat.strongRecOn generalizing off n u with
  | ind fuel ih =>
    match fuel with
    | 0 =>
      have : n = 0 := by omega
      subst n
      rfl
    | 1 =>
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    | j+2 =>
      simp only [loop]
      rw [ih j (by omega) (off+2) (n-2) (addWord f off n u) (by omega)]
      exact consume f off n u

def pseudo (f : ByteArray) (n : Nat) : UInt32 :=
  6 + n.toUInt32 + (loadBe16 f 26).toUInt32 + (loadBe16 f 28).toUInt32 +
    (loadBe16 f 30).toUInt32 + (loadBe16 f 32).toUInt32

theorem tcp_valid (f : ByteArray) (n : Nat) (fits : 34 + n ≤ f.size) :
    (csumFold (loop f 34 n (f.size-34) (pseudo f n)).1 == 0) = tcpChecksumValid f n := by
  rw [loop_sum f _ _ _ _ (by omega)]
  unfold tcpChecksumValid pseudo
  dsimp only
  congr 3
  ac_rfl

def headerVisits : List Visit :=
  let bytes := fun (i n : Nat) => (List.range n).map fun k => Visit.frame (i+k) 1
  [.frame 0 4, .config 6 4, .frame 4 2, .config 10 2,
   .frame 6 4, .config 0 4, .frame 10 2, .config 4 2] ++
  bytes 12 2 ++ bytes 14 1 ++ bytes 20 2 ++ bytes 23 1 ++
  bytes 26 4 ++ [.config 16 4] ++ bytes 30 4 ++ [.config 12 4] ++
  bytes 34 2 ++ [.config 20 2] ++ bytes 16 2 ++ bytes 46 1 ++
  ((List.range 10).flatMap fun j => bytes (14+2*j) 2 ++ [.branch (decide (j < 9))]) ++
  bytes 26 8

def run (cfg : FilterConfig) (f : ByteArray) : Bool × List Visit :=
  if 54 ≤ f.size ∧ f.size ≤ 1514 then
    let total := (loadBe16 f 16).toNat
    let n := total - 20
    let off := (byteAt f 46 >>> 4).toNat
    let tail := loop f 34 n (f.size-34) (pseudo f n)
    let ok :=
      macMatchesAt f 0 cfg.nicMac && macMatchesAt f 6 cfg.nextHopMac &&
      (loadBe16 f 12 == 0x0800) && (byteAt f 14 == 0x45) &&
      ((loadBe16 f 20 &&& (0x3FFF : UInt16)) == 0) && (byteAt f 23 == 6) &&
      (loadBe32 f 26 == cfg.providerIpBe) && (loadBe32 f 30 == cfg.localIpBe) &&
      (loadBe16 f 34 == cfg.providerPort) && decide (40 ≤ total) &&
      decide (14 + total ≤ f.size) && decide (5 ≤ off) && decide (4 * off ≤ n) &&
      (csumFold (csumAddPairs f 14 10 0) == 0) && (csumFold tail.1 == 0)
    (ok, .branch false :: headerVisits ++ tail.2)
  else (false, [.branch true])

theorem run_public (cfg : FilterConfig) {f g : ByteArray} (sz : f.size = g.size) :
    (run cfg f).2 = (run cfg g).2 := by
  unfold run
  rw [sz]
  split
  · dsimp only
    rw [loop_public f g 34 _ ((loadBe16 g 16).toNat - 20) _ _ (pseudo g ((loadBe16 g 16).toNat - 20))]
  · rfl

private theorem reorder (dst src eth ip frag proto provider host port len fits
    minOff maxOff ipSum tcpSum : Bool) :
    (dst && src && eth && ip && frag && proto && provider && host && port &&
      len && fits && minOff && maxOff && ipSum && tcpSum) =
    (dst && src && eth && ip && len && fits && frag && proto && provider &&
      host && ipSum && minOff && maxOff && port && tcpSum) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,j,k,e,f,g,h,n,l,m,i,o⟩
  · rintro ⟨a,b,c,d,j,k,e,f,g,h,n,l,m,i,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩

theorem run_valid (cfg : FilterConfig) (f : ByteArray) :
    (run cfg f).1 = allowedIngressFrame cfg f := by
  have ip : (csumFold (csumAddPairs f 14 10 0) == 0) = ipv4HeaderChecksumValid f := rfl
  unfold run
  split
  · rename_i h
    by_cases hlen : 14 + (loadBe16 f 16).toNat ≤ f.size
    · have fits : 34 + ((loadBe16 f 16).toNat - 20) ≤ f.size := by omega
      simp only [allowedIngressFrame, allowedPacket, tcp_valid f _ fits, ip, h.1, h.2,
        decide_true, Bool.true_and]
      apply reorder
    · simp [allowedIngressFrame, allowedPacket, hlen]
  · rename_i h
    rw [Bool.eq_iff_iff]
    simp only [allowedIngressFrame, allowedPacket, Bool.and_eq_true, decide_eq_true_eq, h, false_and,
      Bool.false_eq_true]

theorem rejected (cfg : FilterConfig) {f g : ByteArray} (sz : f.size = g.size)
    (hf : allowedIngressFrame cfg f = false) (hg : allowedIngressFrame cfg g = false) :
    run cfg f = run cfg g :=
  Prod.ext (by rw [run_valid, run_valid, hf, hg]) (run_public cfg sz)

end Kernel.Proofs.Direct.IngressFilter
